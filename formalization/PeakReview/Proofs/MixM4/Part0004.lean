module

public import PeakReview.Proofs.MixM4.Part0003

/-! Mixed root 4, leaves 77924 through 97797 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrllrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b376471c9ac39b5ac87872e46b4732d6639c66cc369ad0f38c6b64e7186e9cc83666c0ea9cb5c660d96c9bacd39c0f960dd47d03968dc71bce23d072e41b5ce0e36394dd19b5b30e1cb90e6738763c371b06b635c35b1ae072cd6b1b4730d671ab6381ad66da38376075ce0d9c6b3836ad36c69ce039af8606b5356a363666cd34738d39c686b99396d20e9ad1b8764d99b30dab9c401e5c9792366c6bcb0cd75b218d96ba300
  decide +kernel

theorem part_lllllrrrlrrllrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce33e86335b272d469ad93a5e2e4c3741ae43a9d1d619e8c6e8f0cee861ad3359b361ac366d36c0d99b34e0ea7684d6b8cd1bc61ccce636c6d872d1d3a0753d0ecb1da80e9ab57261cd6ac1c9b5b23a6cb666c60f1ba00dd47a19a6d4cd9998e5a39351d636364dd1ba1a3569a9b8cd4d986c6b563689ad4d99ab634359b360dd1036a6cec5c84
  decide +kernel

theorem part_lllllrrrlrrllrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrrrl part_lllllrrrlrrllrlrrrrrr

theorem part_lllllrrrlrrllrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrrl part_lllllrrrlrrllrlrrrrr

theorem part_lllllrrrlrrllrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrl part_lllllrrrlrrllrlrrrr

theorem part_lllllrrrlrrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrllrlrrl part_lllllrrrlrrllrlrrr

theorem part_lllllrrrlrrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrllrlrl part_lllllrrrlrrllrlrr

theorem part_lllllrrrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrllrll part_lllllrrrlrrllrlr

theorem part_lllllrrrlrrllrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d4ad95ab5294
  decide +kernel

theorem part_lllllrrrlrrllrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad69a8f5c196b635a6b86b4d68335b1db0abb38576c284db190
  decide +kernel

theorem part_lllllrrrlrrllrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1e4cdcce39ae61e80dc366c6b46b3a71b0d69b4e36606cce6366cd69b06b66cc0d5a6b36c6cd0d6cd601ad63b399a0d5b689acdb46da00d96eb5a138dc61b66b66835ae839b5e40e56b91d38d8e67381da706ad35a35a6d1ad3720d669ab686b4db23969ad980d9b1cd8d81d66c33972e46b68d6369c6d8d81e9c6d386b980763ad8356ada0e66d6b900355b8ce636733981b1b57cc4366b306ce71d9381ce33a7463666ad4d8d9b0356b1b2d9b1ac0d8d99738b671b361ae41ab4d669ad35a359ac06bc4ec35cc9e66c0355b2d8d6cd06b473393c8dc6e1e702d9b1ac6ccd986d8da366b606cd8d8355b2d8d6cd03a5ce25acb5a49b500
  decide +kernel

theorem part_lllllrrrlrrllrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cdc399cd83a6b668356ca35ce361d96d38d981cb8e3666ce1cb66c039b1d8d874ba686b5a68d6b4d06cad1cd8e6c3a69c8d9b1ad9368d9b072d35b26d98738d80d99ce361b2d9b1b306ad4d5b363580396bb61351ab5c2d9a6d86b4d366d07986ad68d5ad426b4f08356ca56cad528
  decide +kernel

theorem part_lllllrrrlrrllrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrllrrlrrll part_lllllrrrlrrllrrlrrlr

theorem part_lllllrrrlrrllrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b971b83d83728f266e671c0
  decide +kernel

theorem part_lllllrrrlrrllrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrllrrlrrl part_lllllrrrlrrllrrlrrr

theorem part_lllllrrrlrrllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrllrrlrl part_lllllrrrlrrllrrlrr

theorem part_lllllrrrlrrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrllrrll part_lllllrrrlrrllrrlr

theorem part_lllllrrrlrrllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2d9366c4da6d1cf1b1bd061b4e8dce287626b4d3ac6759ac19ccecc30d69a6cd8d95a8ad99ac50ec42
  decide +kernel

theorem part_lllllrrrlrrllrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb6ce34e61e86e38bc67435d8ec36730d606b1ad356a369abb1e1423d3b64c2cb6cce9ad429aba9c510
  decide +kernel

theorem part_lllllrrrlrrllrrrrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x73d0ce93ad1e0db31ec1cf606f40f169b34d3472f139e1e1ad86ce9e06e8f436b439c07a718f4ec8f27901ab36371b0d59cac6ad4e3b19a78c0753ad0e9d80d5572d998dd331c3aad4ecdc039a7b206ccd98d359b386e60e9a74d1d34734c3cb46b4d3583ad479738872e4e5c8759a8d9b1b3603b6274e476334e71ce06ab9ad80dc6e19b1cb31acd34dc6c356cc1ab5353999a680
  decide +kernel

theorem part_lllllrrrlrrllrrrrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x78f23a761adc60d9d8ec0e71ce0ecb46b35a3719cf0e1e2f4473c337206ece07ac75a0ec0ed8e61f07a3d8386cb96c39c6b90d9b2dc4735a606f24f58794f28f16d3637006d8e3b1c399cc371b1ad0d99b31b361ad8d9ac366cd81b35a36367346e06d636b435a66d3a0359b1b31ce2d93666835a6ccd86e39c3b83639e1e18d5b4786d38d9c07663b15ca74e39c35a00
  decide +kernel

theorem part_lllllrrrlrrllrrrrrllll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrllrrrrrlllll part_lllllrrrlrrllrrrrrllllr

theorem part_lllllrrrlrrllrrrrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cbb1b8c7b361d8d81f31cd0f53a81ace8dc6c6c7370f0e5c83719ac6cdc70f21d9b0ecdc0e6d86b586e8dad981b38ec6c6ea006e8e9a4d9e5b0ebb1d8600f3a8aeb4761b3636c36c6e06f1e06e93996ccd987334e67303d4eb00f6c718ee30f2dc6d831ed1d800d5753a2ba6a763474b99c396ce81d2d5b6383a9c79c3a701b3b18f407e338dc3ce1c75ce0e0e71c75b0ceb1e007a69e4d838cfc70f30d1ca0
  decide +kernel

theorem part_lllllrrrlrrllrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrllrrrrrllll part_lllllrrrlrrllrrrrrlllr

theorem part_lllllrrrlrrllrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cbe4778d074ecc1d26ad39c6369ccd8d08f46c78f0f1b1ce0f3361e9b03cc7c6c1c366672c6e3718dc86b66c369d361b839b1cc6cdb60de01ccd8d93a6738db0d83734d873636e0da6c36d86e800dad6274b726b4d6c366c6d81f81ab5a5b36360e036d5a8ea89d50e7473b0733ad06c9ad8d99ae31ae30d5ad1ab94e50d1da335369c4d9b1c6cc6cd1b2b53686b484
  decide +kernel

theorem part_lllllrrrlrrllrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrllrrrrrlll part_lllllrrrlrrllrrrrrllr

theorem part_lllllrrrlrrllrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x78e8bd3a868
  decide +kernel

theorem part_lllllrrrlrrllrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrllrrrrrll part_lllllrrrlrrllrrrrrlr

theorem part_lllllrrrlrrllrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae71e13bc1b839c732f186ba9d18fa306d3b30d9b1acda6e701b8ed074eb4273b0ec783a9d60ddc38733cc76075723ad6a00739c63a67235d8e34e5a4d5cb5d041ad8e5c9cb909d396c3a6b67b1e307ac7a0720e5b638e474b66d3681b730ecc3939c69b396874ec3d06d6cce46b66720dc6b51ad701d68d4ec6d7330f8c00f2b1e95d8a1b3599b2366b3365d63ad0600
  decide +kernel

theorem part_lllllrrrlrrllrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrllrrrrrl part_lllllrrrlrrllrrrrrr

theorem part_lllllrrrlrrllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrllrrrrl part_lllllrrrlrrllrrrrr

theorem part_lllllrrrlrrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrllrrrl part_lllllrrrlrrllrrrr

theorem part_lllllrrrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrllrrl part_lllllrrrlrrllrrr

theorem part_lllllrrrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrllrl part_lllllrrrlrrllrr

theorem part_lllllrrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrlll part_lllllrrrlrrllr

theorem part_lllllrrrlrrlrllllll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad3366c636c71cd8f039c672e60e5a69ad35a1ab398359a69b3363646ccd661ab4d0da66b136c6d873633c61b4da359a6d81b2d9a6361ab6662399e386b91b31b3a331ad4da366c6cd8369b46b4db03666d387339c0d69a9b1a1ccd3966365acc6b46acc1b8e35365c8dc6c6cd86cd8da39c1ae90d56b346b8ccd4d5980d9669a9ad34c6c9ab4b5356698e46acda6c698d9ac3672b4b1cd80
  decide +kernel

theorem part_lllllrrrlrrlrlllllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ae4d99e30da6c366c69b70d86cb9835b19b368c6b646cda366b434d9b18396a4d6672cd1cb9363961b638db1c3968d9b361b86d8f06d8ce435ac6c6cd66b0dc1b638db1e0736c36397206b4d98d66b1ae4d80d96b26cb51a6b4da6733930dad0359a9b36336c78365c9a1ce3396366c726cd8cd06b589ae59a8f4669cad1b366c39b436b47836d1c678c83a9ab96981ad658d672cd0ce9ab96661e80
  decide +kernel

theorem part_lllllrrrlrrlrlllll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrlrllllll part_lllllrrrlrrlrlllllr

theorem part_lllllrrrlrrlrllllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4d68da6731b334e660d66b50dad1c3b1ad35a1ec1b6383b1ace669a1ea1ea27a330d69ab1cbc636635c98da71c9b4e306cd3666a1b3663672726ce9c3983a6b59a06cd66c3a3a6b58781b34d9a6ac35acd83a6cd9876c0dac71e20
  decide +kernel

theorem part_lllllrrrlrrlrllll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrlrlllll part_lllllrrrlrrlrllllr

theorem part_lllllrrrlrrlrlllrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x75366c760e9b38363ad366c1d9b068d6b1ae61b4da1ad368d9c1b366d0dc1d8cd86cb64da66d30d6a6b50d69ad1b360d66cd686bb0399c0d99b31b1ce39c398d98d86ccd4d3673869b31b06b34d99a359a6cd8d34d80
  decide +kernel

theorem part_lllllrrrlrrlrlllrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cad99b31ab5365a83a96ad4d69ac0eb4760db2d369a6c1b5a6cd81cc39c6c738c6b4d8e661b34d668d66b06b63668e6c6b6360d5b31ad981b8d8d66cc6ce60d9a6ce6c0765a35a6a7560ead1b81d334d993969b33660d669a9ad6356836666b49acd69b40e751ad3700d69ad46d35a86cd86cd8d9b0d9c1ce2d1ab58d96b0d6b1ad0e6c730da6d1b4da1b360d69a5a86cd6a39b0d98e6738723658da6c726cd366c1b33661ac87633636399cc6cc6c35a6cd1cd86a6ce346d62d1b34d369b0d668d640
  decide +kernel

theorem part_lllllrrrlrrlrlllrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrlrlllrlll part_lllllrrrlrrlrlllrllr

theorem part_lllllrrrlrrlrlllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x78eb90dc3ad1b99a873839b1ad6b11b8f21da370d6c69acd68e7039b872d6c680e6ce366c1d3a1d723cc76606d9b1ac398eb1d306e370dc3659a9acd68e0e71ce1cc6cce3598d66c6b00ec6b35a1b5b07a26768e326cd8d66c35a6cce60da70f0d6b1b586986cd36639b1b1b8d83669acd86acd60d9b1b33661b4d839b0d9b1b3361ad8d9a6cd06d68ec1c399b1b3361b36366366c1acd9a35686d61b34d9a3669acd8366c3c078ad34e6e1c69e326b0da6b619b5b0e1ac6cc6cd8d98e4d9b31cd8366730d99b00e5b31acdc6d1b81cd8d8e69b0e6b61ae987386cd9b0d66b360e69ad806ad39c65a8e6b475a1c99ccc9b4da8ccdc64356b278ad34db1d19ca6b00
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x733c6335a636c6c69b38c366c6b4d66c366cd81c6ccdac6d8386cd68d9ad0d35b1b6183569ccb51b38db470e3726366c6d866d8d8c0
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b638e4d9c68d9b46d878e1b8e390db31b46cd9b0db41b70dc1b4e36d1c35a0d66c6cce6359b06b35a6b06cd9b0db06cd8d9b1ad0d9b360dac706b4d68db1b1b6360d9ad1acd8d673036c6cd8d9ac1b366b40d9b1cce61b35a6b606cd9b436c06b4d8d9a6c3669ad360d9b1ccd1b358d9b1b30356cd1b3359a1b63666cd03666b31b3661b34d635a6cd81b4da35ac6d00
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9a6c366cd836cd1b60d9ad361b686d8e0db4d6c1b356a39b60770db1e0365b26b8d9a6c1ad8d5a8d9ad606cb64d9ac369c6ce039b1cc738763b0d86ccd8d9a399c6c6b361ccd81ad363999a6b0d9b1ab4d81b3636366c6c366c6b1ad3668d9a0d9a6b4d86b359b01b66c3b361d9a0d99ac6b34d686d35a359b1b3603ad1d386b359b0d9ad3601b669b1ce30d96a6ccd46cb668d99b340d5acd8d961ad4d68d9ad600
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrlrlllrlrrlrl part_lllllrrrlrrlrlllrlrrlrr

theorem part_lllllrrrlrrlrlllrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrlrlllrlrrll part_lllllrrrlrrlrlllrlrrlr

theorem part_lllllrrrlrrlrlllrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd9b0db0da6b3586d6c0dc70dac71b5b0f06ce0da6c6cd8d86d369b06d386cd68db0e703569ac6ae4d686cd8e5a1b33936668d6cc71b31b33660d66b46d33660738e61ab4d5a366c359ac6ccd35a1b3635a6b0366c1b358d6366b1ad0d9b1b1b4d0d6c6b0d6b1b2d9a1ad6356cc1b360397269ad31b6c38d371c61cccd9b18d9c7368e0d5a366731a6cd68db06ad80
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd35a6b435b0d9b1b38dc6c1ad35a0dad1c6cd9ac360d9b361b61ad8d9cc39b3606d8e36d1c0d99b361acd3639c7381ad6c366b41ada3666b358366e06cd6c359b1b398371acd9b0366cd6c1b700db1ac6b4d86b4da366686c9b33598d69cce46cd61b33670e66835a733581b35a366cd836b1ad60d9b1359b361b359b0d66cd81b3635c6cd806b4e5a34d66d33661b60d99ad31b4cda706c9ad8d6c71b36360d9ad01ad8d8ce71ce0d9c70d66cd84d9a676386cd8ce71b06ad3669b34359a6d36036666b34d61ab6686d89acd5a3599b34d0d6c6cd600
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d6c9cd836ce360eb1d83b58773418d69c6cc6d38e61ccf186e636c36c6dc06b4d35a359a6c3667360e9b33a039c6d386e387339c361b36339c61ad34d66b0e71b0d9b1b3686e60d669b1b36306d34d98e666b0d99acc6d1b3341b399c366c366c6b60d59b386ce706b636c0d99b4738e1b36368e71b06ccd8d5acc35a6b4039cce1cd3878e1d6cd0f3439d06ce34e66366c3c71b8e0d6c9ad86d386d370d9c1cce61b39c36c3731d806d34d98d9a39c6cd86cd86d8e1b3360d69ad1ae6398da63666c0db1b1b386b6c3639c1acd8d99b0d9b1b91b8d86d8d8e7003e63b4361e91ad3a639c35b1cc7383669b1ccd8d9a1accd9b01bc71b1e38c3599b346cd8e61accd66c35a6c6cd3600
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8f1c39cb873587c3c0d9b1b39872ce58d68e71e380d66c6cd398e666a1ad35a6b06cd98db1b1cd8d8366c6cd3666c0366c734d8e706cd35a6b06cd9b1b3981b3635a6b0d6cd8366c6ccd986d359ac039c5a6cd8e70ec786c1accd9b0d699ccd83666cd61ad33669ac06cb4d9a6c6cd8d83666cd1b336686b5a3666b3600
  decide +kernel

theorem part_lllllrrrlrrlrlllrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrlrlllrlrrrrrl part_lllllrrrlrrlrlllrlrrrrrr

theorem part_lllllrrrlrrlrlllrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrlrlllrlrrrrl part_lllllrrrlrrlrlllrlrrrrr

theorem part_lllllrrrlrrlrlllrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrlrlllrlrrrl part_lllllrrrlrrlrlllrlrrrr

theorem part_lllllrrrlrrlrlllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrlrlllrlrrl part_lllllrrrlrrlrlllrlrrr

theorem part_lllllrrrlrrlrlllrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrlrlllrlrl part_lllllrrrlrrlrlllrlrr

theorem part_lllllrrrlrrlrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrlrlllrll part_lllllrrrlrrlrlllrlr

theorem part_lllllrrrlrrlrlllrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1da39c783c72c3e8783b2d91ad3668dc6ad6075b2369b476078c3671a729b31b8d63661ad366c36cd0dac70d6d1b61b38371b636c1b70356b646d3a3b506da36036719a6b1b3636c3670e5c9a36586b3636719a6b06b36399a6c35b1cacf1603c6c6c731da39c70f1b0d86b36366c369c69ccc6c6ce3606b34d99a68d66b3435a6b346d680
  decide +kernel

theorem part_lllllrrrlrrlrlllrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38f0d68e59a369b46ce1b4d8e60d9b361b586e6b606d638e6b61e06b668da36d83671b8e06ccd98db1acd8371b3366c1cdb40d66cc6cd61b35b436c03666c6ce339986d38db470d72399cc6c366b5a1b61b6386d8d8d9c035a6ad1cb93364db4719b38c1ad35a6ad035a6b1b393586d8e3936718dc731b0d6cc6d86d8d87338d81ad35a3569cad1ae4e4d981b3635a72b4366cd80d6c72dc61b3663666e3c70da06ad64f1569cd6c3c3339943a9ab959a06e3a6b60e9ab5687a80
  decide +kernel

theorem part_lllllrrrlrrlrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrlrlllrrl part_lllllrrrlrrlrlllrrr

theorem part_lllllrrrlrrlrlllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrlrlllrl part_lllllrrrlrrlrlllrr

theorem part_lllllrrrlrrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lllllrrrlrrlrllll part_lllllrrrlrrlrlllr

theorem part_lllllrrrlrrlrllrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2d6cd1c358d69ce39c369b61b4d83cf01b4d69a6b4d6366c6c0f5680da9b66c1b3634e635ac6d1e3b01b56a6b35a074cd99a6a6d88f50738cd98d5a35b31ad9a09b68db0da71ce0dce1e0db63b03b3391b66cc1b3398d9a8db1ce0d69ad4763b01eb47680db1b1b386cce61ccd3586cd8dc71c8d9c6d363701b63635b0e70e66d86c355a6b0d9b1b1b3363686b4d359a6c00
  decide +kernel

theorem part_lllllrrrlrrlrllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d4dad839b6b603ac6e71b03666d86cd8d36c741b36366c366c726cd8e6c072d9b1c8d9738e70d906b4cd99a709b2e71a371c6d8dc39c0e99b4d9b0e6c1b36b4781ad36366c733986e366c0dc7366c366d8035a66d8e398e58e1acb64e3671b46c6cd8c6d00
  decide +kernel

theorem part_lllllrrrlrrlrllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3cc35a69cd86d3639b037536b40e5ad34d91e90e5c9ae46b34d984e5b38d1b5c3a1b6d1b701d8e35a6d86e37036e1cf07639e03759c8db36601ad35a369b1b3706d8d8d9c0d65ac9acb591b4d8e71b0d9b1ad8738036c6d869b638e6c6c1b3634e6e1b06cd8d366cc6d835a66d8d81acd634e71ce1c8d9b1b36872366731b26cd3668d06b4d39689b38dc70e5c8e5cc6b435b1b61b6361b4e3670359b3361b61ce3b1d839ad07359a370e73a1bac06b58d8d9acd9a1b60db1c735a3701b4ce6c70d9a6cd835b1b6386cd9b40d9a6b58d986ce61b366c35cc0365c9cce63586b2d64d96c8d66d86c6cd300
  decide +kernel

theorem part_lllllrrrlrrlrllrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrlrllrllrl part_lllllrrrlrrlrllrllrr

theorem part_lllllrrrlrrlrllrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrlrllrlll part_lllllrrrlrrlrllrllr

theorem part_lllllrrrlrrlrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b35a366c3c783cc6d336c1f0d9c6e07b0f680d9c5cb3586b358d9ac3666ce1ae603671a731acd1cd8d8d98e5cc6ce0da71cc6d38e41ab635c6c6b303ce1cb93b61dc07b38e63660758d9c5ce34e660f5a0356b711d636cdb01b34e6e1b0db1b8c6ce473636b46c371cd80d5acd1acd3365c9ac701ce5f0e0f31b2e6e1b07ab4d00da6738d8d8e71ad36707701e3639c3b870dad1b4e36c1b68e6781da9ad0f4d80d69b1acd986cb98d68d668d9c6b46b8d9b006cb5a35a6c78dc370f18366c7386cd3639c3b8781acd6c3966a6c6ccd9c00
  decide +kernel

theorem part_lllllrrrlrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrlrllrll part_lllllrrrlrrlrllrlr

theorem part_lllllrrrlrrlrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae71337633661bb27630673a2d3b3986ba461ad3671b30d9b1b36361b360d9b1b5a39c0e5b26b399b06b359b0dac1ce371d3a0395b3366369b1b381d393666cc6da3666cd8036cc9ae6c71cd381b8d723b0dac70d64d9b84d9ac761ce3666d0f381acd369c6b06d3a6d835c6b806adc56ce26cb4d9cc786ce3800f166b1dad8d69b03b4d9ad80e70f98cf1e187b31e38c18d6c9b586d98da1b370dc706cdb47360dcd81d68d9b31b35ad03ad1b4e36c06cb4d9b1d38d835a6c78e4e68e706ccd69ac0d5a9b36366c6c1b36366c6c366b36036731acd61ad366d0d9b31b366c06d368db1b636c0359b2d93666cd87339c39c074d365b26cd68d99b36000f1d178eb426e29e9c8f5a0bb15ce20
  decide +kernel

theorem part_lllllrrrlrrlrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7933a7863b6c1e6c1ce876cd983b66c0dc1b4e393671a36c70e72e1cd60d69b586d8e1ad368da706b71b60dce06d5b31b36c0f1b4e370039c758ec363ad36c1e71b06c365b1cb9c1b38e63639c373871e6c3b003f0f833da1ec186f8e19ec3e0c0
  decide +kernel

theorem part_lllllrrrlrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrlrllrrl part_lllllrrrlrrlrllrrr

theorem part_lllllrrrlrrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrlrllrl part_lllllrrrlrrlrllrr

theorem part_lllllrrrlrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrlrlll part_lllllrrrlrrlrllr
