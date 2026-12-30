module

public import PeakReview.Proofs.MixZ30.Part0032

/-! Mixed root zero, proposed leaf ranks 28227240 through 28249738. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrllrllrrl : start.l.r.r.r.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad368d8da6c6c369c6c6ce360d35b326b51b61ad64d6a36c1ad4da36c369b46d81b30d9a9b61ad3686b535c8d69b41a6ad96356ac356ca6b94356a6ad61ab5356a0d90d99b3636835a6b46d361ad35a369b41b26b64da36369b1b0d9b46c6cda360d9c1b4d8d9c369b1b360d98d6a6b46d3686ad4e6a35a9ad06ce06ccd9b1b36039c6c6e386ce36705b368d8e6c6c3671b3826b4d68d69ad0d9ac6cd60b69b1b61b4d8db0738d8e71b411b366c1b8e3670e71b0b9c6c6e361b3636704d69ad1ad3686cd6366c19b4d8d8da6c6c39c6c738d834366cd80c
  decide +kernel

theorem part_lrrrrlrllrllrrr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad368d9b0da6d1b360cda6c71ad3686ce38d9c7068d9b1b31b36366c1a6b4da366c35a6d1b4d834366cd8399b1b36361a66cd8d9c35a6d1b360e4c6cd366c6c34cd9b1b1b4d8d9b06c98366c6cd86e3705ce339c63666cc26cda366c366c6cd82d69ad1ad3686cd6366c11b3986cd8d9b0dc70b666cc73361366c7386cd8d85ad368d9b0d9b1b360c366c0c
  decide +kernel

theorem part_lrrrrlrllrllrr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrllrllrrl part_lrrrrlrllrllrrr

theorem part_lrrrrlrllrllr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrlrllrllrl part_lrrrrlrllrllrr

theorem part_lrrrrlrllrll : start.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrlrllrlll part_lrrrrlrllrllr

theorem part_lrrrrlrllrlrlll : start.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad35a369b435a6b46b4da0b969ad91ad35c86b53968d69ad904d69b1b31ad35a35a6c16b64d68d69b0e5a6b646b64d6823699b1b4da36985ae4da369c35a6b91ad36826cd8d8d996c8d996c9ad362e640d9b16b4d686cd8b66c45b36366c35a6d1b360e49ad35a35a6b4366d85ad35a0b5a9b2d1ad35b21b4da2d9cc446b4d68da6d0d69ad1b4da0b5a6b46b4d686cd8b5a6b4135a6d1cc6b4d68d69b05ad35a35a6c35a6b46b4d6820c
  decide +kernel

theorem part_lrrrrlrllrlrllr : start.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cb66c36c5b2369b1b386d368d9b04d9b1b1b38b66c1ad4d8d9b0d69b45b4c8366c6cb46cb63996c86ccd9b0d9b1b2d80d9b1b86cd8db05ad35a369b4366c5b4da09b4da366c369ad1b3682d69ad1ad3686b4d68d69ad046cd8d9c2d9b1b1b3636c1365a6d8b46d336369b46cc20c
  decide +kernel

theorem part_lrrrrlrllrlrll : start.l.r.r.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrllrlrlll part_lrrrrlrllrlrllr

theorem part_lrrrrlrllrlrlr : start.l.r.r.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0b66c6c6cd8e704d96e1b2d91b38d8d9b1cc2366c72d1b36366c26cd8d9b0d9b1b1b2d90366c6cb91738b64d9b16c89b36371b0b69b46cd86cd8b64473398b66c6cd84d9c6cc5b36366c20d98d69b46d361b362da6d066d362d69ad90da6d16cd88c6d368d9b0d69b46d360cd69ad91ae4d686b4d68d69ad061b38d8d9b1b0cd69ad1b4da1ad35a369b418e66c6ce3616b4da366c35a6b46d36821b38d366c738366369b1b361b4e38da6c1b8e0d99b36361c9b36398da6c6cd83660d9b360d9b1ce1ce2d916cd8b69b4366c5b36231b3639c369b46cd8335a6b46b4da1b362d69ad0606d30
  decide +kernel

theorem part_lrrrrlrllrlrl : start.l.r.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrlrllrlrll part_lrrrrlrllrlrlr

theorem part_lrrrrlrllrlrrll : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b6935a35a6d0d9a6d85ad935a0cda69cda19b2db135b21ad369a3369cda18635a6b45ab535a86b6935a2d726b4472da4d68d726b43696b626b6472db135b20c35a6d16b535a1ae4d68b5a6d11ada4d7235c9ad0d96a6b646b6935a0c6b535a369b435a6d16b535a0d5a9ab51ad4d686b64d68b5a6b440e6d1b86ce1ad368d99b81b3866b4da6b60e6d86e0d729ad1ad369a0d9b1b0c6e36398da69cda1b8d83663366d86e1b8d86b536c68da69cda06e3861b362d69b4366d85b362339a6e1b386b4da369b606e38635a6b46b4da1ad935a35a6b419cb6c4d6c8d6c9ad0da6cdb05ccdc23036c70
  decide +kernel

theorem part_lrrrrlrllrlrrlr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a369b0d69b45b36235a6d16d3626b935a2d69b44369b1b361ad4d68da6d06b535a8d69b435a6d16ad4d6a0366c6cd86d36366c1ad368d9b0da6c5ad3681b36366c366c6cd8366c6cd86b4d68da6c0366c5b4d86cd8b66c466e36398da731b360e4c6b4da2d6a6b50d726b45ad35a235c9ad1ad35a1b36c370b71b1186cd8d8da6d1b360cd69b46d361b362d69b418d69ad1b361b4da2d9b11ad368b5a9ad0d69ad16b4da2036c70
  decide +kernel

theorem part_lrrrrlrllrlrrl : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrllrlrrll part_lrrrrlrllrlrrlr

theorem part_lrrrrlrllrlrrrl : start.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x736c370e635a6d1cd370366c6c366c35b26d34736c3706ba58d68d69b41b39c366c1b360dc71a6d34db4371b06d8d86c6cd6c370dc70d69ad1b4d39b40d9b1b60d9b035b26b46d3686cdb0b66c46c6cd370d98d6c9ad1b4db0366c6c361ad368da6c35b26b46d360d8d96a6b646b64d686d39b60cd69ad906c0d6a6b46d3986ad539a8d69ad06cd874b5b1372366c35d2c6b4356cd89ad91b361ad6c4dc8db0366c6c1b8e34d69b35b06da360d9b1b0d69ad1b4e6d06cd9639ac35a9ad06cd8d81b363639c6b4738d681b8e3369b1b38366c6c35c9b46cd86e4e36c35a6d06cd8db035b331ad8d87368d8e635a6cd1ccdc0d9b1b0366c6c6cd8d68e71ad00db1b0
  decide +kernel

theorem part_lrrrrlrllrlrrrr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d36366c366c5cc8cd9b85b3626d362d9b118d9b1b1b4d8d9b066b4da369b0d9b16b4da0c366c6ce3619b4d8d9c35a6d1b4d831b36366c3996cd8366c5b361b4d8b6710366c6c6cd8d9b07266d363670d69ad1b4d83670c7334d9b1b38393371b1cc6d36366c1b3186cce71b0ccd9c6c6cd8d9c1c98d9b1b1ccb67066cd8b69b0d9b16cd88c0dc70
  decide +kernel

theorem part_lrrrrlrllrlrrr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrrlrllrlrrrl part_lrrrrlrllrlrrrr

theorem part_lrrrrlrllrlrr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrlrllrlrrl part_lrrrrlrllrlrrr

theorem part_lrrrrlrllrlr : start.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrlrllrlrl part_lrrrrlrllrlrr

theorem part_lrrrrlrllrl : start.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrllrll part_lrrrrlrllrlr

theorem part_lrrrrlrllrr : start.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1bbc9262dd4666ccd9b1b0d9b1b1e6c3b037331ab9c6c7303791c1acdc6c6c3c71b6c1cc7335a6b46b635b0371b03a6ba67a1a0db6470eb66e0d9b0e66d86b701e5366c6ce1b38d9c1b39b0db0d9ce1b601d9ba1c9b3639d839c6e03a6cdc3c6c39c6e8369b1b366c1b363c6c01d96e30da6e336c7037331e3339c6c73007d198e56b71e1a39b61c69da3b0e760dc6e80e9b74660dd46074de8e30e0
  decide +kernel

theorem part_lrrrrlrllr : start.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrllrl part_lrrrrlrllrr

theorem part_lrrrrlrll : start.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrlll part_lrrrrlrllr

theorem part_lrrrrlrlrlllll : start.l.r.r.r.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad35a35a6cb64366d1d35a0e4d69ab51b2d9365b21b35a366b41d23595aca6ce39c2b671ce146ccb664d96c72d16cb6397221ab539995b328d69b2b650726cad539c73856cd8a3665b326cb639722e5b1ad10d69acad946b53656a8369c0
  decide +kernel

theorem part_lrrrrlrlrllllrlll : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b536c8da6d0d6a6d91b4da0e6c6c6cd8366c365acd89b2d991ad6365b306cb6c4d696cd88d69ad906cd8d9b0d9b1b3606d360da71b1b38d86d38d8d9c6c1b386cb664db235ca6d0d96cc9ad91ad94db20d9b1b361b36366c0da6c0d9c6ce1b38e706cd8d9b06cd86d8da371b0da6d1b360d9b1ce1b3639c0d9b1b07338e66399b1ccc366c36a6d1b4e1b5368d9c1b36366c1ad8d80
  decide +kernel

theorem part_lrrrrlrlrllllrllr : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b58da369b435a9b91b4da0e6c6c6cd8d8366c6b60d99ad331cb6661b35a35ac1b335a6c6365b32366b1ad606cd8d9b0d9b1b3606cd8d9b0369c6cd986ce39b06d38db0d9c6d81b3635a1ad4da35a9b435ca6d1ad4da0d9b346cd9c1b36366c0d9b1ad80d9c6ce1b38d9c1b38d986ce6366c1b636c371b0db1b61b8d8366c6c6cd8d8399b386ce60738dad0e66d8399b1cce0d9b1b360da6d1b4da1b536369c1b35a366d0db1b60733670d9b00
  decide +kernel

theorem part_lrrrrlrlrllllrll : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrrlrlrllllrlll part_lrrrrlrlrllllrllr

theorem part_lrrrrlrlrllllrlr : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3358d99a8d9b0d9c6c738e1b38d8e7186b6360d9b1cd86e361b31ccdad0d9b8399b1b38366c6c0d71ac6cc733358e666c8d9a6c1b33670d98d6c6cd86b8d86b4d80d99ac6ccd469b38d8e718da71c738c3661b38d98d399c6cc7333661b306b358d3999b31ccce61b30d9b19acd359a3580
  decide +kernel

theorem part_lrrrrlrlrllllrl : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrlrlrllllrll part_lrrrrlrlrllllrlr

theorem part_lrrrrlrlrllllrrl : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6e38e4db36361c6d9a6d0e0ec75873ac1b8e1ce369b0e6763839c6cd86ce9c036cd8c766c61b66c63b621b5b18ecd8c36b4c767181b2d9b18db3630e5ce31b9c60d96cd8c6cd9b186cb5b18d6cd8c0366c6c6ad5356a86d36366c6d80d6e370d8dc70764d3a70ec9a764e0f38c6cd8c7663b21e66c639c73863b3631d6c601b36368d996cc9aad50d6c6c6ce70d9b00eb19a6e39b0dd0dc6c1b64f2369d0db31d91b93a0e5b26d91ad936c86cb598db3630e5b26d901b3356a6b4366cd81b998e9c731d38e9c1d93a3b2743ce2764764e80d99ab535a1b335b1b00
  decide +kernel

theorem part_lrrrrlrlrllllrrr : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b63398d972366c36c6c6ce1b363639c6c1b36360e719ccc738ce661b361b36366c366c6cd8366c6cd8366c6c0d9b31b5a366c6c1acd63668e719b631ad1b36360356b469cad99b30d98738ce663999c8d366c6cd86cd8d86cd8d9c1b306bb1a8d66b1a7334d68d980
  decide +kernel

theorem part_lrrrrlrlrllllrr : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrlrllllrrl part_lrrrrlrlrllllrrr

theorem part_lrrrrlrlrllllr : start.l.r.r.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrlrlrllllrl part_lrrrrlrlrllllrr

theorem part_lrrrrlrlrllll : start.l.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrlrlllll part_lrrrrlrlrllllr

theorem part_lrrrrlrlrlllrl : start.l.r.r.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d5a35a6ad435a6b46b4d6839359ac6b35686ad68d66b418d9b19b3631b36366c32e71ce191b34ad653671b3869738e70c86ab539c6c66e3623569cce63366c60726ccd366c56ca3656a6cd8ae6c50d5a6cd8b646b4d9a66c8390
  decide +kernel

theorem part_lrrrrlrlrlllrrlll : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb64d6a36716c9b2e643569ad1b2d935b20d9ad1b360e635a9ad1b2d9365b21ad35a365b26cb641b36366c1b0d69b46c6b64da3686b4e3635a9b46c1a6b4d68d96c9ad435a71ab4d68366d1b360d0d6c5b3272d6c46cb664d6c86ccb64d5ce2365b326b5a41b36366c371b81b31b32d9b1366c5ac8d9b16cd8d89ad8b664365b32732d91ad8b5b1366c5b320d6c6cd86b4d9b0366c1ad939a36c36c9b1b0d6c9b46c6d9368d8366365b26b646cb664d6c8732d935b23696b26b641ad8d9b0da6cd81b380
  decide +kernel

theorem part_lrrrrlrlrlllrrllr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b62d935b2365b326b643996c9ad91ad8b59396d8835a6cd86d35b03670d96c9ccb646ccb99a4db16b21b2d9365a365ac9b38b641b4d6c366b41cc35b26d1ad61ad936366b41ad9368da35b26d1ad81b386cb535b2365ac9ad90d5a6b46cb64d6c8369ad61b35a0e60d96cc9ad91cb94dc86cb664d6c8d96cc9ad906cd8d9b0d9b1b3606d8d86ccb66c6c4d96cc8d996cd8e26cb6643665ce3626b62d991b32d9b1b1365b320d9b1b361b36366c0da6c1b4d8d9b34369b1b366835b26d1b61b4d8db036c6c365b29ad91ae53686cb664d6c8d96cc9ad906cd6366cd0d6c6cd81b4d80
  decide +kernel

theorem part_lrrrrlrlrlllrrll : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_lrrrrlrlrlllrrlll part_lrrrrlrlrlllrrllr

theorem part_lrrrrlrlrlllrrlr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd3c363671b0d69d1b1b38d836635b26cd1ad86b64e68d686cb7135a368d6c9b346d81b360e6c73a1b4e706d36369b06cc6d38d9ad0d9c6cd6835a71b61b4e36c0d9b0399b1cce1ccd8e661b386e4d8d8da71b0db26d1b1b4e360da6c1b39c366c39b1b60d9b0d9c6cd687339b06ce36c399b06d3603a71b1ce386ccd9866ad9368d8d6b89b46c36c9d1b1b64e8d8346cd8da70e71ce0cda71b1b4e361d3363a66c1a1ccce663666cc34d6c9b46c6d38d86d93a36369c6c1b0e66c73361a6ce36399b0e66c7338340
  decide +kernel

theorem part_lrrrrlrlrlllrrl : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lrrrrlrlrlllrrll part_lrrrrlrlrlllrrlr

theorem part_lrrrrlrlrlllrrrll : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b368d8d9b0ec674d872e0d9a9b1ccd35b06b4d8d66d81cb9365c8e5c9ce2e435a6b46b4d972035a669b38cd91b334d99b21b2b65a355ab41ad334d9b19b30d699a6cd8cd4365a6d3346cb4d99a0359b0d671c9b3399b0d66ccd835b31d606e363670e5b3272e91b64e5c86d35c8da6d01b2d98db2365b26d90d6c9b646b64db20d9b319b31b3633661b363364e6c5b21ad3364d9c66cc35b19b26ce336407335a9d0d7380
  decide +kernel

theorem part_lrrrrlrlrlllrrrlr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b93665d88d9ab90d9ae46d3683ad8d86c75cc6b60d87670d3ad1b03a71b389b3986cd6366c4dc6cd81b39936c366c6cc9b369c06cb5939c5b236c5b626cd8b66c439726cb64762ec4d9b16b480d699b26b633646b4cd9366c66c86cb4d972365a6cb41b363364d9b19b30d6c66a6cd8cd98365a6d2d91b2d3696c80e6731b360dc7361b86e361d9a6b0d8ec6ce0eb1b1d81b3635a4d9b360d9b1b1b366c0d9b1b26b8d9ac1ace366cd80d96d689b362d99b11b398d99b3072ec4d9b16d88d9cc6cb6406cb6635b3630d96cc6b598356c9ad91ab64d6c8366c66cc6cd8cd9b186ce63366366c66cc1ad3364d6c66b4c35a66c9b36336601b3635a9ad4366c6cd80
  decide +kernel

theorem part_lrrrrlrlrlllrrrl : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrrlrlrlllrrrll part_lrrrrlrlrlllrrrlr

theorem part_lrrrrlrlrlllrrrrl : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d35b32366d436746d8366c6cd834d69b2e46cd721b35a3686d39b0d9b06c35b2746c6d93a361d38e3a71c1a738b64d96c8d9a5b26cb66c4365c9ad91ab935b20d9b86cd8360d6c6c731b363661a6d363670e6c7386cd83986d4e3636718e999ccc34d65c9ad6c46d36c86b4d6c8da6d41b36366c1cc0
  decide +kernel

theorem part_lrrrrlrlrlllrrrrr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4b64d96cd88d69ad690d5c9b2d9b11ad35ad20d9b1cd86e360d98e5d89b362d6c46b935a5b21cb9366c5d88d726b2e41b36366c35b1b3606cd8396d26cd1b61ad9368d86ad9b135b23635b49ad1b06cc6cd8b664d96cd88da5b326b690d9b16c9b2d9c46cd8b664d96cd8835b1b361ad366c0d9b0369b46cd86cda366c1b8d8d9b06cd86d8d68dc6e0d9ad1b60d9b1b361b36366c0d69b06d36363671b0db26c6c6ce360d9b0d96c9ad91b4dc86d2d935b48da6d906cd8e70d9b1b606b4d80
  decide +kernel

theorem part_lrrrrlrlrlllrrrr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrrlrlrlllrrrrl part_lrrrrlrlrlllrrrrr

theorem part_lrrrrlrlrlllrrr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrrlrlrlllrrrl part_lrrrrlrlrlllrrrr

theorem part_lrrrrlrlrlllrr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrrlrlrlllrrl part_lrrrrlrlrlllrrr

theorem part_lrrrrlrlrlllr : start.l.r.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrlrlllrl part_lrrrrlrlrlllrr

theorem part_lrrrrlrlrlll : start.l.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrlrllll part_lrrrrlrlrlllr

theorem part_lrrrrlrlrllrlll : start.l.r.r.r.r.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b62db1365b22d96d26cb644d9ad16cda26cd8b66c45ad8cd9ac635b16cd888d9ad1b35a1b2db05b35a366b4365cd826b4d68d69ad0d9b16b4d682d69ab51ad356a1b36335a6b410d9b1b3856cd8e70a6d8db0db1b0d2da6d86cd8691b2d939722d96c9cb9136c5b626cb645b62db1365b220e4e5b272d916b4d689b4b69365b48b96c9cb6446d8d6b0d96d82d9b1cb61359ad1ad35686b62d69ad05ad8d9ac365ad6086e370ad9b14d9b1b361a5b8dc32365b272e45ae4d7226d2db1365b22d96c9b2d9106d8e0
  decide +kernel

theorem part_lrrrrlrlrllrllr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad362d69b1365b272e45cb64e5c88e71a5ce349b8d8e5b0b69b61cb610d5a9acad9946cb64d6696b348398d996c9ad35a2d9b11b8d8b64d9b1cb6173637086ad4d95a8d65b26b4d8b66c41b64e0
  decide +kernel

theorem part_lrrrrlrlrllrll : start.l.r.r.r.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrlrlrllrlll part_lrrrrlrlrllrllr

theorem part_lrrrrlrlrllrlrlll : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b536369b435a9b46d360d9ac6cd86d8db0399b361b398359b331ad61ad636a1acda6635ac366b1ad606b4d68d9ad0d9b1ad35a06cd9b0d9cc0d7326cd646cd8d8d9b1b3606e4e3669b1b36366c06d368d9b4da0da6d1ad366c6cd806cd8da6d0d9ce06ad4d5b388d5a6d9b10d6a6d1ad4d6a0d69ab51ad3666c873366c359ab40d99b4da1b39c03671cc6ce36706cd8db0db1b06cd8d9b0d9c6ce06d8da371b0db1b46e360d9ad1b35a1b636c0da6c6d3686cd8da6c0738d9a6d368371d30d9c6b3669b341ccdb6036a6b46b535b21ce39c0da6e91b4ed06b4dac8da6c1ad3666c8d69acd60d9ad1b35a06b4d68d69ab4366c6cda00
  decide +kernel

theorem part_lrrrrlrlrllrlrllrl : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b399a3674da1b1b36366c0d69ccb46b936716c86d35a35a6ad036c6c7386d8da36706b4d99ac366c6cd8d9b0359ab51b35a06b4d68d69b2d90d69ad1ad35a036d1c67398e9b0dd1c1ccb6713671cc8d9b16cd89b36366c435b26b51b2d9c4d9c73206d9ac3d0f136c6c766c3835b1ad86b6366c1cd8dd06ad4d96c8d69ad1ad8d9b00e65a9b2d9c46cd8b5936716cd886ad35a8e65a6cb67100
  decide +kernel

theorem part_lrrrrlrlrllrlrllrr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d368d9da0d69b51b4d835a6cb646cd8d9b1b3606cd68d9ad035a6b46b4d686cda369b40d6ccc6b4b91ad8db06ad96356a35ac6b41ab4d9b16cc8d5a6ccb664366ad1acd96a06b4d68d69ad0d9b1b4d680dd271b4d8da6d073a63a61b5b136366c6c6cd8d9b039c6d3635b1b601ad4d68d96ce26b990d69b46b535a074d39a36b4e60db4d1b59b0366c5c9d2d9b186b98dd340d96c9b2d91b2d9365b21b2d93696c8d96c9b33640d69ad1ad4d5a1ad368d69ad00
  decide +kernel

theorem part_lrrrrlrlrllrlrllr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrlrllrlrllrl part_lrrrrlrlrllrlrllrr

theorem part_lrrrrlrlrllrlrll : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrlrllrlrlll part_lrrrrlrlrllrlrllr

theorem part_lrrrrlrlrllrlrlr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e33366c730da6d1b5368738e70399ccd9b06ce61b38d9ad368396ce6c06b535a35729ad4366c6cda036c9b1b4e1cb4dc8db26c1d33d0d366b4c6e61d38dd0369b46cd4dcc1b4e369b00db26d1ce1b4da39c1b39ad836369b61b360e71d3686cd81cb3671a396b627391b64db06cb536d88d6b49b4035b86cd86b8d706cd8d686ce36cd0e71b583671b61ce360e71ce1b3607337434d9b1b3c0e66c6cd83671b36369b06d8dc1ce8d9acd8399b5b01b38d9c366c06b66366c6b0d6c73872e37073398d9b0369b1b1b4d8e61b3d0cd9b1ce0e71ce1b3600
  decide +kernel

theorem part_lrrrrlrlrllrlrl : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrlrlrllrlrll part_lrrrrlrlrllrlrlr

theorem part_lrrrrlrlrllrlrrll : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b8dc36371c36cd9b0dcc1db361b606d731b60ed99b00dc7686d86e3ad836c1e36c39b839d86d83b1b61b36c1cec39e00ecce6c31ce39c31b59b18eccdb0c1d9b18e71ce18dad8c766c606cd9b18e71b86c366cd8c6d9b18366ccd8c738e70c6cd9b18db3370c0366c6cd86ab664d5b321b36366c366c6cd80d9ec38dc70d9d8e1b61b39c36c06cd8ce4e74668d9b19b27638cd0d9b1c6cd8c6e370cd9b18738e70cd9b18e71ce19ce370c06cd8da6c399ce0d9973326ccb664399ce1b361b4d8d69b439c6d3600
  decide +kernel

theorem part_lrrrrlrlrllrlrrlr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1bb0dc366c3746e1ce0db366c36c1b66cd86d81b66cd86d83b66c36c0366761cc6cec39c1b36c36c39d86d8366d86d873b0db00e71ce19b8d8c738e70ce71ce18738e70ce66e18e71ce19ce39c306e358d8d9ad1b0e71b871b8d8e0e71ce1c6cd8d8738e70e39c738700d9c6d361b366c1b32d993665b321b3670d9cc366c6b4da1b366c0359eb4760f0ed9b07073761b87386ec370d9c06cd8cdb0d9b19b2366c66d686cd8cd90d9b46c6cd6a1b3638d9b1c1b358d8d69ab50d9b1c6cd8e01b4da369b4369b1b4da0e71c5b638d8c7332e71b10d9b1b3686ce366c1ad35a35a9ad0d69b46b4da00
  decide +kernel

theorem part_lrrrrlrlrllrlrrl : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrlrllrlrrll part_lrrrrlrlrllrlrrlr
