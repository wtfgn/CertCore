import CertCore.Json

/-!
# UTF-8 JSON string tests (M4 fix)
-/

open CertCore

#guard (JValue.parse "\"λ\"").isSome
#guard (JValue.parse "\"\\u03bb\"").isSome
#guard (JValue.parse "\"\\ud83d\\ude00\"").isSome
#guard (JValue.parse "\"a\\u00e9b\"").isSome
#guard (JValue.parse "\"\\ud800\"").isNone
#guard (JValue.parse "\"\\udc00\"").isNone