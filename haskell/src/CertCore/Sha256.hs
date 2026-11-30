{-# LANGUAGE OverloadedStrings #-}

module CertCore.Sha256
  ( sha256
  , sha256Hex
  ) where

import Data.Bits
import qualified Data.ByteString as BS
import Data.Text (Text)
import qualified Data.Text as T
import Data.Word (Word32, Word64, Word8)

k :: [Word32]
k =
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5
  , 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
  , 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3
  , 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
  , 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc
  , 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
  , 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7
  , 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
  , 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13
  , 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
  , 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3
  , 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
  , 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5
  , 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
  , 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208
  , 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ]

initial :: [Word32]
initial =
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a
  , 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

rotr :: Word32 -> Int -> Word32
rotr x n = (x `shiftR` n) .|. (x `shiftL` (32 - n))

ch :: Word32 -> Word32 -> Word32 -> Word32
ch x y z = (x .&. y) `xor` (complement x .&. z)

maj :: Word32 -> Word32 -> Word32 -> Word32
maj x y z = (x .&. y) `xor` (x .&. z) `xor` (y .&. z)

bigSigma0, bigSigma1, smallSigma0, smallSigma1 :: Word32 -> Word32
bigSigma0 x = rotr x 2 `xor` rotr x 13 `xor` rotr x 22
bigSigma1 x = rotr x 6 `xor` rotr x 11 `xor` rotr x 25
smallSigma0 x = rotr x 7 `xor` rotr x 18 `xor` shiftR x 3
smallSigma1 x = rotr x 17 `xor` rotr x 19 `xor` shiftR x 10

be32 :: BS.ByteString -> Word32
be32 bs =
  (fromIntegral (BS.index bs 0) `shiftL` 24)
    .|. (fromIntegral (BS.index bs 1) `shiftL` 16)
    .|. (fromIntegral (BS.index bs 2) `shiftL` 8)
    .|. fromIntegral (BS.index bs 3)

wordBytes :: Word32 -> [Word8]
wordBytes w =
  [ fromIntegral (w `shiftR` 24)
  , fromIntegral (w `shiftR` 16)
  , fromIntegral (w `shiftR` 8)
  , fromIntegral w
  ]

pad :: BS.ByteString -> BS.ByteString
pad msg =
  let l = BS.length msg
      rem64 = (l + 1) `mod` 64
      zeros = (56 + 64 - rem64) `mod` 64
      bits = fromIntegral (l * 8) :: Word64
      lenBytes = [fromIntegral (bits `shiftR` (56 - 8 * i)) | i <- [0 .. 7]]
   in BS.concat [msg, BS.singleton 0x80, BS.replicate zeros 0, BS.pack lenBytes]

blocks :: BS.ByteString -> [BS.ByteString]
blocks bs
  | BS.null bs = []
  | otherwise = let (a, b) = BS.splitAt 64 bs in a : blocks b

schedule :: BS.ByteString -> [Word32]
schedule block =
  let w0 = [be32 (BS.take 4 (BS.drop (4 * i) block)) | i <- [0 .. 15]]
      extend ws i =
        ws
          ++ [ smallSigma1 (ws !! (i + 14))
                 + ws !! (i + 9)
                 + smallSigma0 (ws !! (i + 1))
                 + ws !! i
             ]
   in foldl' extend w0 [0 .. 47]

compress :: [Word32] -> BS.ByteString -> [Word32]
compress h block =
  let w = schedule block
      (a0, b0, c0, d0, e0, f0, g0, h0) =
        (h !! 0, h !! 1, h !! 2, h !! 3, h !! 4, h !! 5, h !! 6, h !! 7)
      step (a, b, c, d, e, f, g, hh) t =
        let t1 = hh + bigSigma1 e + ch e f g + k !! t + w !! t
            t2 = bigSigma0 a + maj a b c
         in (t1 + t2, a, b, c, d + t1, e, f, g)
      (a, b, c, d, e, f, g, hh) = foldl' step (a0, b0, c0, d0, e0, f0, g0, h0) [0 .. 63]
   in zipWith (+) h [a, b, c, d, e, f, g, hh]

sha256Words :: BS.ByteString -> [Word32]
sha256Words msg = foldl' compress initial (blocks (pad msg))

sha256 :: BS.ByteString -> BS.ByteString
sha256 = BS.pack . concatMap wordBytes . sha256Words

hexDigit :: Word8 -> Char
hexDigit n
  | n < 10 = toEnum (fromIntegral n + 48)
  | otherwise = toEnum (fromIntegral n + 87)

sha256Hex :: BS.ByteString -> Text
sha256Hex = T.pack . concatMap ((\b -> [hexDigit (b `shiftR` 4), hexDigit (b .&. 15)]) . fromIntegral) . BS.unpack . sha256
