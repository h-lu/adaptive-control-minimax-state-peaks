module

public import PeakReview.Proofs.MixM4.Part0063

/-! Mixed root 4, leaves 1256752 through 1276686 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrrrlrrlrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d96c366c6b61cc35a6cd1b36365b03669b361b36369b439b1b3606d366ce1b39c0365b61c9d8e6346cd8d96c36c6b8721b36366c365b61ab64359b346ce70d96c03996a6d8dc2e711cd8dc3371c4d9b61b3619b3639b086ad3996a3671732736370cdc710366b46ab5356a1b35a6b40eb706d8e1e4e46cb9b0db1b0ed8dc1b8e06b8cdc730e6c6d8366c73636c1b6370369b46d386d368da6d06b63670d6c6d36836c6d8079392eb61b8e1e4e4372dc1b6386dc70dc706cb66c39b1b60d9b1cd8e6c1b63806cb4dc716c8db1b85ce26cda39b0b6c6e10d5ccb4732d4db1b85ce206cd69ad0d9b40
  decide +kernel

theorem part_llrlrrrrrrlrrlrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b6393a68e9cc75c390d9b1b361ae358e46cd3668d9b1b2d80e65ad34e98734e68d9b1cb61b4d8e40d6732d4732d4e6c6e16e3886b5a35a732d40d9ad35a1b360de4e49d7274363a733706d8e1b5c9d01b3997670e4d981b5359ccb50d9b581b36c36c0
  decide +kernel

theorem part_llrlrrrrrrlrrlrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrrlrrrll part_llrlrrrrrrlrrlrrrlr

theorem part_llrlrrrrrrlrrlrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b993996e4e60e71b94369ad61cda0dc71b8e0e97939874e4ec72366cd1b2d8e5b2072ec4d8e69cc7935c7206ad5a365a6e38b990d6a9ad399681ce65d70e70e60d9b990e6b586da80db1b86b53a86d8db0d6c9ae40
  decide +kernel

theorem part_llrlrrrrrrlrrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrrlrrrl part_llrlrrrrrrlrrlrrrr

theorem part_llrlrrrrrrlrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrrlrrl part_llrlrrrrrrlrrlrrr

theorem part_llrlrrrrrrlrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrrlrl part_llrlrrrrrrlrrlrr

theorem part_llrlrrrrrrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrrll part_llrlrrrrrrlrrlr

theorem part_llrlrrrrrrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cce6363671d86e3872e43a669b38e90e6e47387363706ce39c1b9939c7393a6835b1ae60da6b5686cda0e6da47387363701b6370d69d0e6c6d86b53680d978ce6361ae99a1cccd35a3c6d1ce1cd8d8738e703699a9b638e9d00e5ad5872d90ecb9c7311db21d5ce28ed418
  decide +kernel

theorem part_llrlrrrrrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrrl part_llrlrrrrrrlrrr

theorem part_llrlrrrrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrl part_llrlrrrrrrlrr

theorem part_llrlrrrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrrrrll part_llrlrrrrrrlr

theorem part_llrlrrrrrrr : start.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1f1e1d1b8e0fcb9c43f103f161f3cc503771b8786f0e06ef30ba03f0cd39c6ce0f89f3c23f101cee379c0ec39e1e00
  decide +kernel

theorem part_llrlrrrrrr : start.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrrrrl part_llrlrrrrrrr

theorem part_llrlrrrrr : start.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrrl part_llrlrrrrrr

theorem part_llrlrrrr : start.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrl part_llrlrrrrr

theorem part_llrlrrr : start.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrl part_llrlrrrr

theorem part_llrlrr : start.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r (by decide +kernel) part_llrlrrl part_llrlrrr

theorem part_llrlr : start.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r (by decide +kernel) part_llrlrl part_llrlrr

theorem part_llrl : start.l.l.r.l.ok :=
  Work.join start.l.l.r.l (by decide +kernel) part_llrll part_llrlr

theorem part_llrrll : start.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1bc4f88d7e0e710
  decide +kernel

theorem part_llrrlrllll : start.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7e4c2af791c2f66c2d3ab68718f25d31dc6d0e3b8701f01e65f09d8be9846f92395b2f53a8d9ce81038f56a2cbad35a39ad81c75a3b0759a9ab6356c0e39d01ec03a9d4753a86ce7415b362ad635ac56a6c36715a9ad8b1b4d8ad4db1682eb446ad9b14d5ad8a356cd8a6ad9b1437382ba56a6c6ad4d1b335b0ad4e968d6cd15a9ac175a21ba8e3d12b55732c6ce2b5366c5a1b4d566ce2c16b4e88d5cca6ad9b14753572a1b536a3a6b505b26d362b535a6b45ce235b1b456a6cd68b5b10d9b166a6b4da2d1b362d3535a9ad1682d9a6cd840
  decide +kernel

theorem part_llrrlrlllrlllll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8cd4d8d9a6c3995a9ad1b362b5366a0cd9b1b361b2d918d5a9b33661b361ab4d99b308da74c6cd86d8ad4d9a3a56a6d419b363668d96c8c6ad36676330b59b336610d66c71b38b4d63686b4b59ac7419b35a36c326d3635a6c35a6c6ad360b666cc6b511b362d3568d68d9b169b62d1ad0d9c5a6ad1ad1b362d367168d6833569ab51b3587618d66c6ccd1ab4d8d5a9b05acd3598d56a882
  decide +kernel

theorem part_llrrlrlllrllllrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrllllrrlll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cd8e63b1d83666cc6d1acda1d8ec0d9b33661a6cd6a31b1b65a8d636ad1a360d66b1acd4366c6c6cd8e706cda339c53636b466d8a6c1b360
  decide +kernel

theorem part_llrrlrlllrllllrrllrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82f0d9a6cd1acd6858d9b33661a6cd68a3669ac6cd8d9b05d1acd8d69ad0b1ad66a335ad18366c6cd86b4d9b05ad3626b358d6b0b69b11b8cdb186cd8d9b0e66c73360b669ce13666cc6b36685ad635a2366c71b36380d9b0
  decide +kernel

theorem part_llrrlrlllrllllrrllrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7336366c3669b1cd360d35acd60d9b1b361b36366c19d6835b33661b34c6b3666cc360e9d19b31ce36399d8ec06bb306cd8d98e66c6cd833b306d99b23635b33661b03669ad1acd8da1ce35a366c6b419b2d8d99ac35b46cb66c0c6cd8d9b0d9b1b360cd9a6cd86ccd9a186d35a3639b0d69b1b6072cd639a3966b1ce0d66b1ccd1ccb6c3563b19a0d35a6b46d9b03569ac6ad4d61b3636359b1b066cd8366c6cd1b36369b06cd86d686cd8d9a366c6cd833b00d9b0
  decide +kernel

theorem part_llrrlrlllrllllrrllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llrrlrlllrllllrrllrl part_llrrlrlllrllllrrllrr

theorem part_llrrlrlllrllllrrll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrrlrlllrllllrrlll part_llrrlrlllrllllrrllr

theorem part_llrrlrlllrllllrrlr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c35a6cd834cd69b361b5a163666a6cd366869acd6366cc30d9b1ccd86cd8d69b06c9b686cd8d9b0d9b1b360cf06b4d99b30e6635a6ccd9868366b61b616ce26d638b6991ad86cd8d66c35a6cd834d6b1b613669b361b366866ccd98d6cc239c66cd8dc0366c36b4715ca9ad368ae651b34d9b0d66cd0b35ac6d858d69acd61a6cd8a1cace563a369b16ce26d362e646b606ce0e99d31b1cd8e6361ad368cd9c6358d66ad919b35a31b06ad98d6a1ccd36366c6c355a9b1b38ad4d8366c0
  decide +kernel

theorem part_llrrlrlllrllllrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrrlrlllrllllrrll part_llrrlrlllrllllrrlr

theorem part_llrrlrlllrllllrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d5a35b1b0dacd1b360d69b661ad360d9b1b31b2cd51ab66355aa1acd99b30d66ccd980d99b26cd8d9b06ce31b3366366c6cd83476366c3ac61acd9a6cc358d5a6cd8d9a1b0ec6d361d8e6c035a6c3ac66d8c731d8e3a6366c6b606b358d9b342cda6d14ec67630d69b33661c6b35ac29d8ce606cd83a719ce31ad3635a6c6d361a1acd6356b0738ce663669b34366c0d666b6686b34d587598ecc1b59b0d6d839c1ad99b30d8d5b34d9870d9a6cd1acd51acd6a0eccd1b361d99a2c6ccd8d6359b1ab01ad361ccd4ecc760d6c761cc35b335866b59b0c74d6c39876633b14d9a0d9b0763a336636a6d1b3686c6b36366c360d69b0e9c66cc6cd8da9a10
  decide +kernel

theorem part_llrrlrlllrllllrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrrlrlllrllllrrl part_llrrlrlllrllllrrr

theorem part_llrrlrlllrllllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r (by decide +kernel) part_llrrlrlllrllllrl part_llrrlrlllrllllrr

theorem part_llrrlrlllrllll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l (by decide +kernel) part_llrrlrlllrlllll part_llrrlrlllrllllr

theorem part_llrrlrlllrlllrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab5a359ad0d9ad60b5b1d1367169b38b46cd8b4db1686ad68e569cad05b35639b08d66ba742d0d66b46acd9b1686b35a39672d05b35c366c26b62d3a5a3a5a6d0d9c5a6ce2d1b362d35b1682d5a6b346b356846b3d385a0db1b1729b35ac370b71b11ab9b4785a1b5359ad0e6d42d6c6d135a6b472b4d5a1b535a6b05b3639b08de169ad368d6b1ab5a0be102
  decide +kernel

theorem part_llrrlrlllrlllrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrlllrrrllll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6e3639b82da4d9b1b361b36366c16cdc23669b8dc16e26cd8d9b0d9b1b360b66c4371c5a6d8d9b0e6d0b66c478f0e70b64d9b1b361ad35b05b8d8835d8c6b986cd68e5a762d034
  decide +kernel

theorem part_llrrlrlllrlllrrrlllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x73359b0d66a6b34399ce1ce3a740cdd1ada1ba36d604eb19d89b346cd361cb4db16ce2369b172766c2ec419b35a366c399ad1ccdb16823b1b46b91b61b36366c365ad2369b46d0359a9ccc6ad4e61b4e3970d9c6b62e066b6358d6b46b6826cd8d9b0db16b6274ba474ba4da0cd9b1b361ace5a359ad046d38e5a8ec366c6b46cb51ccd6036d8735ac1e374178dd0dc2738d68d69b473390d9ac738d68336d1ad9ac1b36b411b2d36da1a721b359d8b43566b4e96836b99686cd69ad362dc40ce6b586cd9ac1ba36d68135c9d1cce46d3a35b19ad8879c4ea3b85c8eb69b427b11eb0bd8419d38e70e6730e71d3874e8e9d0235d36c19e26ccd9b1d33b1c0cdb4da180d8
  decide +kernel

theorem part_llrrlrlllrlllrrrlll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l (by decide +kernel) part_llrrlrlllrlllrrrllll part_llrrlrlllrlllrrrlllr

theorem part_llrrlrlllrlllrrrllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x72d9c2d728dc6c74e8e6d819b3371b82371c6e39d0672b66e11b5a35a6b439b50da6c6b635b034e6c6e1cce9b6060e59b71c2f246dc62da8dc71b4d6b0dd05cb7470833a6d8758d6b413a66e4b91ae5368d99b3705b486b5a399b92e416e39d08
  decide +kernel

theorem part_llrrlrlllrlllrrrll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llrrlrlllrlllrrrlll part_llrrlrlllrlllrrrllr

theorem part_llrrlrlllrlllrrrlr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1acf25a3a59cb71c2dc90d6b46b39682f1e84da9b35a1cda85a8db1b16c9b36366c366cd82da6c473a366d8371b6c0cd9c6e8f04d69ad1aad536686cd8d99b2d066ccd670d9ada0c1ccb4db1c5ca36e1b16c9ad8d9ac39ad82db1b106d98d99cda36360d6c6cd681a6b4d9c5ca3725c9ad8db0b66c435b1ad367172839b4736830
  decide +kernel

theorem part_llrrlrlllrlllrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrrlrlllrlllrrrll part_llrrlrlllrlllrrrlr

theorem part_llrrlrlllrlllrrrrll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b66c6b0d8d99b34d6163ac6cd8759a28eb3459d98a6b363568eb10d9b1b3986ad3668d5a73066da6d06cd8d9b0d9ac6cd82e86ccd399b1b3a740dd0d9a6b1b36366c19d06cd8d6366c6cd833b30d9a6b1b36366c170d6cd8d986c6b366c6cd0b0366635b336166b66c29d8ce947662bb14ea5a86cd8d9b0d69ad0b66c4d66c6b4d685b3636c235d8c3669b1ad366c16d8d89ad66c2d6cd846ba6068
  decide +kernel

theorem part_llrrlrlllrlllrrrrlr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c399b30e36c6cd1cda170d9a6c6cd8d9b06cd86ccd8d9b1b360c3666c6cd8d9b071b3363669b342e1ab669ac366c356cd35860db1b1b619b8e2e46ce3566c39d1b3683670e6c6e1d861b5359b0e6c35ce0e366b46d85d2366c6cd86acda359b06cd86ad9b0d99ac3034e674b90db1b169cac6b3635a336c6c46cd8d6c2cd9b16366ccd866cd8872b4d68d9c716c8d9c5c9ad1b3638cd906760
  decide +kernel

theorem part_llrrlrlllrlllrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrrlrlllrlllrrrrll part_llrrlrlllrlllrrrrlr

theorem part_llrrlrlllrlllrrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd833b8366c6cd86b6366c170d5b363b1d1b06b1acd366c6cd8360d99a6cd8d9b06c6ccd8d9b1b360b1e999b30d8d6cd35860d9b1b3586b6366c17386d8d9b0e6d0b1b36399b0d9b1b360cdc366c6cd86b4d9b06706ace6a356a730d9b2c6cec660cd9d3a0d9ac6cd86b6366b05e0e6763b06cd86cd398e6c73819b5a6d06cd8d9b0d9b1b360cf300d9635b1b34736859cd8d8a6ce3669b3433666cd851acd8d69b342cd9b1b614d6b3619ad98a1b8d8b65366b61b616d8e235ce30da6cd873685b3626b4d9a35a6b42d9b1b11ccd6c6068
  decide +kernel

theorem part_llrrlrlllrlllrrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72cce568d9b1b361ad8726b5b0da30d6cd86b619b8d8b46cd8d9b0d9b1b360d9b0d9b1b361ad18365c6ccdc2d6472e2d68e6d46c7361a6ce3708336e136672cb472b4d635ad1b466c86ce5a3a672e2e419c8
  decide +kernel

theorem part_llrrlrlllrlllrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrrlrlllrlllrrrrrl part_llrrlrlllrlllrrrrrr

theorem part_llrrlrlllrlllrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrrlrlllrlllrrrrl part_llrrlrlllrlllrrrrr

theorem part_llrrlrlllrlllrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrrlrlllrlllrrrl part_llrrlrlllrlllrrrr

theorem part_llrrlrlllrlllrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llrrlrlllrlllrrl part_llrrlrlllrlllrrr

theorem part_llrrlrlllrlllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrrlrlllrlllrl part_llrrlrlllrlllrr

theorem part_llrrlrlllrlll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrrlrlllrllll part_llrrlrlllrlllr

theorem part_llrrlrlllrllrl : start.l.l.r.r.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1acd8dc66a6d0da6c72b4d60e98d9b1ad361b36359b07236678f0c6cd8d9b06d386ccd98d9b1b360e43b19b631cd1d68d9b0d6cd1a39b06d8d8ce54f19b2359b31acd9b069b358dad0c76336c606b4d86e334d9a36c66e31cd0d5a6b1b638ae54dc66c0d9b074e8ce718d9b1b34356cc6b50d99ccc6cd36686cd80d9b1ad3686b645ad93689b36366c366c6cd82d69b361cd6c11cab4e568dad1b15b38a6d636c3369c60d9b172b4d63a0e4d696acd6386cb5b11a359b1e3398d86d3639969b074c6cd8d69b0d9b1ad360e40b5a6cd86b45b4d89acd98d9b342da6d11ad36355a6c3696b4d683365b361ad913666cc6cd3661b31ab5356a21cab4dac71728e6b46e196ce29b34d9a35a6cd82d6a6d104
  decide +kernel

theorem part_llrrlrlllrllrr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad6359ad0d9b60b39b46e14d69ab472ad4d9c672a1b4b66c619b2d6c4d6c88d66cb46cb636b61b16b21acd68d66cb4169ad68d9ad0d9ad60b1b366c36c2b6c714d9ac6cd6869b6370c366c6cd86b6366c171b6366c39b42c6b366366c6cd83658d66cc6b4d9b068395a732d4746cd6c370b671366cd86d85b68e235ce30394e5672b1d1b8d8b94d9ac6d85b4e235cc1ad8ce569cad1d068371c59ca9cd68d8cb67146d356b439b0b4dc6c58d9ac6ce2d36c717286d366b078f419b4d6c36c320b956e38b94746d8d8b4da6ae561cda16d8d88d6cb07538e55b38b946d04
  decide +kernel

theorem part_llrrlrlllrllr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_llrrlrlllrllrl part_llrrlrlllrllrr

theorem part_llrrlrlllrll : start.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrlrlllrlll part_llrrlrlllrllr

theorem part_llrrlrlllrlrll : start.l.l.r.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b2d9b0d995ad32365a9b32b594359a6cd3661acd3666cc0d9a6b1b2d46b365a86cd668d6b340e9d86c6cc6ccd6356a366b50d6ad1ad5a0d66c6b361d3a06cd874e34d98e669ad8ec1b53a70366c1ad4d8d9b0ec7619763b0c8d55a9ce32e6641b334d6c6b61d3a1d3a360d9b0d66c6cd8e99a14d9a6cc6b4d8d9b06b4d996a80b59b2d916d629acd6366c1ad62eb135b1d81acd8d9b1b3434d9a6cd36618d6ad16b588d99b34d619b359b0a758bb104
  decide +kernel

theorem part_llrrlrlllrlrlrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b363668d69b1b4d82d96b46ad913666b3585b3359b08da359a6cd8d9a19acd8d96cd09ad9a2d9b3446d0d9672d1b2d35a1acd68d66d8b416b5366c26d363668db169ad1cb4d82d69b31ad35a11ae91cb53635a6c359d2d1b62d4d682d96c9acd984d99ac6d3636685acd63669b34235c82
  decide +kernel

theorem part_llrrlrlllrlrlrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrlrlrrrll : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d68b6b135b61ad8366c69d3a0d5b34d86c6ccd99ac2c766366c3b3187662cdb314dac5b588366c33a5729ad1ad3a61acd9b0b366c53b19d8c3ac56d8a6cd41a63ac761b1b31ad5a2ec535b61b360d66c69d3b01b32763363668e99a9b1ad4ec60c8
  decide +kernel

theorem part_llrrlrlllrlrlrrrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b66c34d6cd858ea6cd876628ecc59d98a6b363568dac435a6b46b5b06736362c6cd366c6cd8366c366c6b6366c186b36366c6cd836359b1b35a1635b34d61b361ad9a6c303670e366d856cd8a7633b11d98adb14e6a1b32cd5366c6da19b36239b1b859b38a6cd66c3366d1066366c6b6686ccd586d98db306b59b0d6c39c1b666b0d8d6cd3618ea6cd8766383b31b361d98a6ccd6cd0d99ab01b36273536c760db1a6c35acd866b629d33a61d8ce94e6a0e50
  decide +kernel

theorem part_llrrlrlllrlrlrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrrlrlllrlrlrrrll part_llrrlrlllrlrlrrrlr

theorem part_llrrlrlllrlrlrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8d6c39c3a746c3b315d8a6cd58e46d4ba4d6c6d80e4b5a6c738d1d2ba539a35a9b63064d99a6b6c35b0d8e9d1a1b361b336359b1d33428e71b1b31cb4db1a35a6c196cd358d6a6c6cd8326d3363a66c5ad30b596c6cd2d9910
  decide +kernel

theorem part_llrrlrlllrlrlrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrrlrlllrlrlrrrl part_llrrlrlllrlrlrrrr

theorem part_llrrlrlllrlrlrr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrrlrlllrlrlrrl part_llrrlrlllrlrlrrr

theorem part_llrrlrlllrlrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_llrrlrlllrlrlrl part_llrrlrlllrlrlrr

theorem part_llrrlrlllrlrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrrlrlllrlrll part_llrrlrlllrlrlr

theorem part_llrrlrlllrlrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738cd98d9b586cd86c6b5a35b43436c6c3666b1b3636c761a1b360d9a6cd1ab66c1b34d9a356a0d6996b26b635b0d8bb1d86c51acad653b1d1b17334a1b3366366c6cd83666cc6ad9a0366c6cd86c6cd66b0d9b58361b4d8d9c9b68d6c06b4d686cd8d9b0d9b1b34d8366c1ad3999b30da6c35a6ccd98721acd99ac366b358363b31d986c39ce1d8d1ad68d6c1b336635a36b1ad0dac6d6035a6b4366c6b61b1d8e8d87334d8e6726d8db01b360d69cccd986d361ad3666cc20b669b33661a6b359ac31d8ba46cd66c3366b36136b1ad46cd606cd8d9a366c6cd8335a6cd1b35a1366ad1b386cd688d9a6cd1acd8da6c19b3358d9b1b360c6cd5a364d9ad104
  decide +kernel

theorem part_llrrlrlllrlrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b6359b0e9ad60ba744d9a6cd1ad8d66c16cd639b08da359b1b361acd6359ad05ad35a26b358d9a6cd0b59b1ad35846d0e746e169b4d66b0e6d0b6c6c46d46b58d672d0e9ab5a0b5b1d135a6b46b4d86ad58dc5a78b416cd68d9b08d6b02
  decide +kernel

theorem part_llrrlrlllrlrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrlrrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x732cdc6c5cc8d9b16a738e6c3366c4359ccb46b371b16ce20b366b1b39c5a1b4d6b414db19b8c6e4d1b6366c366c639b6387341cab53719a39b1b619b38a6d8cdc606cc9ab4d639c672a6cd0d66d1cab4d96a0d0e71ce19b38a6cd9b0d9c3673618738d9b0ce71b8536cd86cd86b66c306cd8b5369b46da19b8d88d9b46c66cac6b4d635b1b360d98d9b1b68607271ab366c5ce236715ca9ae70cd6c4366ce2d1ab371b168331d9a36c6c35ce1b83669ac6b46d8d683a9b361d98c6ccd9b1b30d99b580d9b1acd9a1a6cd8d9b431b68d9b0d6d8686b366c6cd8363669ad35a1a3ab46d8d86b59b0d9b00d9b136c66d8c733474ce98e61b8d8ae54e6c66e30d99cd856cd8a758cdb181a0
  decide +kernel

theorem part_llrrlrlllrlrrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cce63a730e72731ccd6c366c0d9c56a9b6336c61b36336714ec6ce1b6303671359b473353986b3568d59b62d419366cd86cdc1d8e86d98db0d87398e6366c6d61b6360e9ae1d8c6cd99ac366b3601ad3626ce63b1d1b0d9a6c7339360d0dc74a6b66c35b06cdb0d9b0e9d06d8cd6c63a6cd87630ec6cd87629acd8d5a369ab01b36362735368d69d38366c66a9d33a476336c539a832763a36366359b1ad46cd61ad668d6cc1b359b0d6c3a740d9b13a669b31b34db1d8369cc1a0
  decide +kernel

theorem part_llrrlrlllrlrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llrrlrlllrlrrrrrl part_llrrlrlllrlrrrrrr

theorem part_llrrlrlllrlrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llrrlrlllrlrrrrl part_llrrlrlllrlrrrrr

theorem part_llrrlrlllrlrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrrlrlllrlrrrl part_llrrlrlllrlrrrr

theorem part_llrrlrlllrlrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrrlrlllrlrrl part_llrrlrlllrlrrr

theorem part_llrrlrlllrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrrlrlllrlrl part_llrrlrlllrlrr

theorem part_llrrlrlllrl : start.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrlrlllrll part_llrrlrlllrlr
