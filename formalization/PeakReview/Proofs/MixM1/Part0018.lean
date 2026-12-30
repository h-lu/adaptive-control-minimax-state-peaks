module

public import PeakReview.Proofs.MixM1.Part0017

/-! Mixed root 1, leaves 352303 through 372284 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrlrllrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b9c363c9ec741ce3d3a0d9e603ce1e7079c6ce8d9d03d31b3cc03e386dc706e370f3b03ce39c06cf30de0ee1bc70736c0db46ce86cb4d68d731b980d9b58d6b435a7331acdb8668366c6d36a01b9738366c7b1c1ce3c83c5b8f06ce8f0e9b986f01b66b46ce86cd9a36740db358da6b400e71e70ee0dc7073639e4738e072d9c397383ae61c366d1ab935cc874e66e06738e9d0d93690dce1e707386d3635b26d0d69b360b9731d389b00d5ad1ab5356a1acd4d5b38c8e706d710
  decide +kernel

theorem part_llrlrllrllrlrllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllrllrlll part_llrlrllrllrlrllrllrllr

theorem part_llrlrllrllrlrllrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce371b60e71b37036366c7339c1ad3d0639e1ce8e9d81ce3746d81d730e1cce98ec71b638366d1d9b30360f51b4d9c369b35a06d9b1b360731b5a9acd91aad96a0eb68ea0d1ad355b2d0d9d1ccf307339cc399d980f51b4d9b0d6a6cd9a03ab568ea87a43734d93731b36343c666c9b8e6366c606d6a6b4d91ab4d96a0730371d86e19b32738d9b836760d8d6c75b074f4186b9b1b4724f4a8d96cd8d9b439b1b431ad9ce1d1d240d8dc666cd8b51ce370d3a71d3b066ce21d4d5b2b0674ea388
  decide +kernel

theorem part_llrlrllrllrlrllrllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7c38f3b079c1ce3ce0e760366c7c70f3b039c79d06cf300e9d1b8d9b41cec366c1b9c6cd83b8dc06cda356a6ccd90d6c72e9c0ce7474e86d8c6cd8c1cb6761b3b03a71b6366c0f3876741e71ce039d1b3b072d35a35cc73981b636d0d5b2d1b4d6c06cd9b586d356a1b3635b0036c770f0e70738f38761ce0738d9b0d9c3b30f465cd8b439c6cd86e3a1d9b83874d5ad0f42d9ce19e203a9aad5a86acd5a8dc1b0
  decide +kernel

theorem part_llrlrllrllrlrllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrllrlrllrllrlrl part_llrlrllrllrlrllrllrlrr

theorem part_llrlrllrllrlrllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrlrllrllrll part_llrlrllrllrlrllrllrlr

theorem part_llrlrllrllrlrllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ec3d83763b0366c6b5361b3630ec79c1bb18f3879b06ec383d871e70ece0e71e707b0073b0da7633986d8f3871cc074e35ac70d83d87ad06cd8d9b0dc6b681ec760d66b1c1e70f4e0f61c7ce0e71e706cec07b0e3e47363ce0d9e7003b1d86d8f38761ce0e71e70ec3c700d6b1b1ab4d5a3741e8e40
  decide +kernel

theorem part_llrlrllrllrlrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrllrllrl part_llrlrllrllrlrllrllrr

theorem part_llrlrllrllrlrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllrlll part_llrlrllrllrlrllrllr

theorem part_llrlrllrllrlrllrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b379c6e836e36036dc70de40db371b383739603ce1f387076c3b607c2f3c1e707c3c35a6da36b6039b61cec1d9b8072e9b8dad03c7c1e703b1c763b05b3371c27339b1b4d6839c6b601e70f3835b3636cd86d9b01f0f83b68eb403b398eb61dc078b78f01dc398e68d731b36366c366c6ce6036c6d1b98e6c1d1ccd9b35a0037cf03e67301e7ce01dc38e71cd87706b4b436b4b4738db0d8e71d1b20f3871cd8e6d83b38371b87701ae66d316b988e5b361cb61d8f0d9cd0e71d000
  decide +kernel

theorem part_llrlrllrllrlrllrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b678e6e1c1ce8f8d9b06dc039d8ce66ce1ccdc700f9c3ce0ee1db01df20f0f1ece3a07f1c1ecd803cd8d873639c367383ce1d81e3c39c3b87836731ad85ce3a3641dc7387360f1e1cd8e7074dc6d83ce03978f06e70ee06ce63b1e0e9b63b03734d9b0d6c01b5b193a36ce70ec31b5a50d69acd946cb64dc66cb400
  decide +kernel

theorem part_llrlrllrllrlrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrllrllrlrllrlrll part_llrlrllrllrlrllrlrlr

theorem part_llrlrllrllrlrllrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1f88bbb8f0766e01f2f1c03d16ece0f8b39c7386cd8f6c1e00fc581fc70f69d8077c700f17e1e0f33b839c6c0ed8dcc1dc3c3a6d8dcc03ae399b06e38d6a3b366c39b3601e38e9d3b03669b8d85d9b1b336600de6707b1e0eb3cd8399b700799b0ecd1bb360f80ebb0e66e0738e35b30f38d9b0dc6cd8000
  decide +kernel

theorem part_llrlrllrllrlrllrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7c9f1e03e4371bb8e6c1d9b01bce8dd81bb4db003e9f3c03ec072f279c71e307a78396ce8e67601dc66e30e5d1db31e700e5b8d9c1cce6c2eb6366cc01ece0f89e71e1ce303b38758f870799c6e30e6751e6ce1b9b0007ee0f81f8e1ee00efc701e1e9b60ec78769b603b86d8e6c3b80f1c79d06ccd9b0bb4d6c074ec3b0d6a5cb6c03e63b81cb5ac6d98f380769b60ec7c1da6d80799d8738ec0dc6c737074766c7336603c7879d06cce71b0b5ad366c000
  decide +kernel

theorem part_llrlrllrllrlrllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrllrllrlrllrlrrl part_llrlrllrllrlrllrlrrr

theorem part_llrlrllrllrlrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrllrlrllrlrl part_llrlrllrllrlrllrlrr

theorem part_llrlrllrllrlrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrlrllrll part_llrlrllrllrlrllrlr

theorem part_llrlrllrllrlrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3a36e6d06f0366b671ae0dd80f49b636c359ac1bb1c39c472f271cdc6cd83ce1b06ce5ae706c0e9c6ce746ce0d9b3980d66a6ad586ad3568e61b9c41d394dca35af46c36cd81cb66cd86e606b5368d5a93603d38d9b0d9b3606e4db36c36d06e71b4e80eec760db6380d99b346cd3580
  decide +kernel

theorem part_llrlrllrllrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrllrl part_llrlrllrllrlrllrr

theorem part_llrlrllrllrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrllrllrlrlll part_llrlrllrllrlrllr

theorem part_llrlrllrllrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b379c3ce0f356b06c3d38798766b35a0dc06e71b47638db00d9bd3a1e70766b4d683781e9d0f383b35a6cd81bb00dd8e39c3b1d1f0e00
  decide +kernel

theorem part_llrlrllrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrllrllrlrll part_llrlrllrllrlrlr

theorem part_llrlrllrllrlrrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7f09e660bd385ad9b0e66ace65a835b361ccd9b01e4cec98cd9b1b360d99ccd26ad81b36366b990d9b0bcc7986e71ce076638dcae506cdad0d9d81b360d66ce359c39c73826ae6731ce39846d9c731ca4eaa074e370ce9c6c6ce39839d3a1ce9d06c74ce98e67303d3a16ad356365a35a6b1b2d07a62d5a9ab40e9ba1b38bb8c706ad8d9a5d9886e39b0dc6ad81acd61cecd876436ec38d66b4371c439d668ea86f1c6c74733620db1bb4986d8dad4d40d9b0738e63a746c3b4d8769c1ada35c0d5d9c3a83569ab50e55d98e8d876107746d86e83b2e90dc56cccd686adaa35b0ec740f38c766c6c1d9b1c3d21b8dc3366c3b1d86c6cd83d316b4d6876280
  decide +kernel

theorem part_llrlrllrllrlrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7b38dc6c366c6cd81e8b6ce7076c1cd8db41ba3d0db1b601e71cc738e60ee8dc1d8738db30e66d9a01f42db1d86b66c1b99b0db0d9b36039e4735a1c6d4e8e6366d1ce0d9b1b346cd8d9b00e9d86ec37074f46e0753a3b1c6d0763d0e6bb036763d3074f1d80e71cf41cd68e74ec036673346b4d99a01cf0f0ec779c7207383ccd9c366cd81f22e676686ccea700edb3436c36c1d9c7386cd8ec07c2ec71b661b5a3b0d6cd0371cd6871ccd8e6730d99b31ab66800
  decide +kernel

theorem part_llrlrllrllrlrrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrlrrlllll part_llrlrllrllrlrrllllr

theorem part_llrlrllrllrlrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7b370f07a791b6c1b30793b30ed8d8d87671ce1b363b0074f2703d938ed8e6c361e71b0d9d1c0f46b47671cc3d3a360eb4d93661d9a6c03c99e8d680
  decide +kernel

theorem part_llrlrllrllrlrrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrlrrllll part_llrlrllrllrlrrlllr

theorem part_llrlrllrllrlrrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x77630b7631d9d68760f3339d86c07a0dcb731d9b0396d8ec07e26ec74072db1d8396cec0e9b372d1c36738366d9a1b36a06bce1e0d9b1b361b8d980f26ec7076cc70ecce0eb636c1cb59ac00
  decide +kernel

theorem part_llrlrllrllrlrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrllrllrlrrlll part_llrlrllrllrlrrllr

theorem part_llrlrllrllrlrrlrlllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d8d8d67c3c0da756b036786ce1d399cc6e6070d9b1b1b99cc1c74e3b1d0eb4d6399ae40c35cc6cd8ecd3606d8d8d78e0e9d6b01b2e8e75a0e71b86e9b47307035b3617636d8398ec6db07630f27469d3a39d06ae6681d6a2f1b1b63b078e36c6d81b8e636c70ec6d86d8db01aba668e81cb787386e1b8d8dc1d48d73a3a6371c73a0e666ce39821e4cd69ce8e70dc6e0e71cc6e3700d6cd36178db60e63b1b6c1cc3a669ce8e61acd680e5b2d939c69b8d86ad9a07a2dc6e1ce1b8e1b3639c36706ad6300d6ac6ad683b1d8763b06cd86b9359ad1b50f19d3861d8e3b1d0e71b0ead36668759ad072e399073a38d355b8c8e9c6c69d6b0ce56a06b588
  decide +kernel

theorem part_llrlrllrllrlrrlrllllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7671b8d835c9d38e63b4da3603ace66c1b2cd6c756c03b363b21d9a6ea039d99b3074cf38e70e6e0e71b1b37006ece358396cb64e666e361ad406e7671b380dcecd8d9b003969ac72e4e5a1d6b1d13a34ed34d627a94754e80e6738738e70766730eccd60eccd3666c1d5b334072e4eb361d981d2b33535656a9a6ab07339c35c3b1c7a30d69d8e0d56aad40
  decide +kernel

theorem part_llrlrllrllrlrrlrllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_llrlrllrllrlrrlrlllllll part_llrlrllrllrlrrlrllllllr

theorem part_llrlrllrllrlrrlrlllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d9ae35c0f26e703b386ba35d0eb635b01d38d9cc6cd83b369d8039e9c1bce075d1b1db1c0db386cd8ed8ec00e66e386d9b1b61b398d6c06b3366c6cd82d6c71ad4da06cce71b0cd99b34768e8e704f19bc31ce3b0e71d9b03a66d1d4cd6cc06d8ece0d738766c0d9c6ce86b35807d8c7b1c0e5ce1e9c74e80e99b2d9b09d9d9b06ec0ecdac360ec66ce8d730763359b400d6c6ad4d5a878b4e563725a6d8da2d0d69b40
  decide +kernel

theorem part_llrlrllrllrlrrlrlllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3cc771c0ecce876761b1b731c0372766740ecce879e1b87678e1e01ea3c9e43a75b0766c763b06cec0f33a636c6d8366d007667439e663acc0369d33a705f09d6c2d1acd9b0b69d136cd85c86b64d35b1b61ab635b05ba36239c7386a738e70ce9d874e841b363b360b93a75b05c8d999726cccb90db1d9874c5ca9b35366b0d66b42da9472b34d9c725ad35a280
  decide +kernel

theorem part_llrlrllrllrlrrlrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlrrlrlllllrl part_llrlrllrllrlrrlrlllllrr

theorem part_llrlrllrllrlrrlrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrlrrlrllllll part_llrlrllrllrlrrlrlllllr

theorem part_llrlrllrllrlrrlrllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce3670ecd366c0cd9b3875ad0635c9ea85cc8d9c6cc6b58dc731bc701f41b3a36760ecd8e66c0e1e339c3b4d366d0335d31d5acc1835cce63667383669ad39827666ce61d44757331d13a87a2f1b1e38763c36c6d81b8d39c3b1d1b63681ae9988d7339c3669ce0d9a7334e60c35ce398e71ce8395ce3427574cd1d440e939d1c7273370b664763b0dd0d98d731d49ccdc21b95395aad41c8
  decide +kernel

theorem part_llrlrllrllrlrrlrllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ce3786c357334755ad340d99b361ad4e731e701b4f50366c6c738e7071ccdc3b34d9b40c35c9b8d8e6c3b4d8d81cd8d8e786e0e674c75a66b4d6806cb670d6cc75a0d9b1b99cc1d3d00dad178e38ec670e6673a3986b941e8b99d8ec1d8e3c781cd3a63b1c6cda07521adc6e1b1b8d361d23ce3939c73835733421d33ce39c39c39c69cc0d9b345d8dc3c3b1b1e0e9d1a73a3986ae66035cb9356cd1d41adc6e1b86e36361d480d5ad31ad90ec761d36c1d3b0d86d5b34743721d8cec70ec761d3b03b3634db1b0755b4d0756ccd0f01b8ccda3a66c6c9e33606ae5668e0
  decide +kernel

theorem part_llrlrllrllrlrrlrllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrlrrlrllllrll part_llrlrllrllrlrrlrllllrlr

theorem part_llrlrllrllrlrrlrllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ec760eb43ce18da761b398d9ce066e35c6ce830f2766b41e743b0763c366e1b3703d0e71b3a3673060d9b1b39c1ce3b0f1c7981d5b346ad9a07a8b9c73a1ea06d9b1b3986cd8e66cd038d6b4d9b0d9a6cd8306ce636c39c6e70733b03b34d9b0d9ac6cd6035a6ccd9ac174e38ec761ada036cd879873b0de606b6639c76361b3b1d8075ab1aae5c9a81e8b66c6ce61b366399b3607a803a6ab56a0d6d9361ae71acd8738e701d1ad96635d3a8d8d908
  decide +kernel

theorem part_llrlrllrllrlrrlrllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x76c6d86cf30d9e380f89ce36746ce80ee3c1b3b0d9d83a6cd8e71ce01e38d9b1ce60dd1b3b0766c6cd803cc766e1b079c3ae8d9cc07671b1ace78e1b80ece1b3b0d9d83b363673003c5cce1ea36731b3c7073371a39c763601b398dce0e78798738f036cd8d9ac366c6cd9806b366c33699b361d8e39c18e5e278e3b0db478763b0399c6d638da60763b0d731d8366733a61ab66807b1f073c1acce763b06cec03c5cce1b6731b39873371b0d9d8d803b5a1d9b8763b06cec0ece98e9d0d9d01b339c6c3d0ec678e3b1d0dc6c763b01d8ce99cc74e36369800d59ad351d3d0b935a35cc7566ad417272e41b8e9d0b9359ad1b5168e71d8ec16dc26cd366c35a6cd0b69c43747169a9d3b0e742e5356ad1d1680
  decide +kernel

theorem part_llrlrllrllrlrrlrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrlrrlrllllrrl part_llrlrllrllrlrrlrllllrrr

theorem part_llrlrllrllrlrrlrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlrrlrllllrl part_llrlrllrllrlrrlrllllrr

theorem part_llrlrllrllrlrrlrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrlrrlrlllll part_llrlrllrllrlrrlrllllr

theorem part_llrlrllrllrlrrlrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1f8cd9e03e4366cd873371b079c38d6c35a6d9360f31e1adb072d36a6d00dbe1c3b9c3606cd8d9b0e66d61b38dac03e8f9c07e6075b383d3a371b303bcc1e4dccdb1e600ecd9c1e59b5cc01b63a35b0d6c6d86b360e5a6b46e2e4e5a1ad367168d9a6b407638f61c3c7b83c0e9b3ce81e9c3e0799c33b1e6d03ad616e079c6e8d9c0f273b03c9ba7873636c0759a2dd803a71d3a1ab359a356ad00
  decide +kernel

theorem part_llrlrllrllrlrrlrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x77ce0f606ece1bb00d9b31b3661ad8e35d2d0d6cd86c6b3b1680db3e1c35ec381b36366c3674733a80f1f383dc07a3e707ce01db1b61f1c0f31ce3d3a03cce1b99b63b01e673833b876b00f638d99b079d1ec780793c6cec780f3361bb1e1b3636c00738da36c71ad835a6a72d3586b3535a6a0738f1c39c7c383b63b06ec1e70e1da8b9e0d6c1f1c367703ce1c3b336685e3b07a2d80dc6b5380
  decide +kernel

theorem part_llrlrllrllrlrrlrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrllrllrlrrlrlllrl part_llrlrllrllrlrrlrlllrr

theorem part_llrlrllrllrlrrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrllrllrlrrlrllll part_llrlrllrllrlrrlrlllr

theorem part_llrlrllrllrlrrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ba799b3818fb05f47836e39d03ce3c39e1ce0d9ce1d8e3b1e00f8e1f17338738f0e786e003f98337b8f0e71ce01fc63b8f001f89d7708799ab90e7663b8d8ec01e3c983e85ec7361e3b03cd8d9d836c6cf00d73398dc7339c1ce701ce639c35b1b36366c366c6ce600e5b398dce61f01cec3c35a6d8d9b0e6cd80738b5cc3cce6366c3b1d86cd80e6c6d1b361d1cb66c73346cd8e71b003ce3c1ec73878d81d979c23c5cce639d1cce70739c01d99e23c5cce639b39879b803b361e71b1d81ce335cc3cce639c6e0e71ce1b8d8000fd885fe3818f98bce31d5e708766770c3b361e71b1d8078e600
  decide +kernel

theorem part_llrlrllrllrlrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrllrllrlrrlrlll part_llrlrllrllrlrrlrllr

theorem part_llrlrllrllrlrrlrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e763b073b33606c78f0e70e99d87a035c9d33ab61d60db3616af190ec99ad9b09d5ac6d4399cc60dd31d2ec61cec93b3361e40d66738d8ecc26accd9b1d9847365939b2c87633b196a3a6d38d9c2366c74c03ce398dc6c7383b1c763874e39c078f0b663b25b3a274b91cd93721b3b3635a23a5d43675a46cea03d3a16ab535656a8d65aa399ab51b2d907a62d5a6ac6a9b358d96a00
  decide +kernel

theorem part_llrlrllrllrlrrlrlrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f42d98da99ad366c26bc4735b318dd886bad3235c39b1ae03b172cd4d9a69b16c8d65aa39c72b51b2d641d2d66a69b358d580eccd9b07939c6e1d9b1b01d66cd8365b386b63ad01d9c790ecd8ea073b2d90e99e71ce1ce1b34e60375986b9726ad98e039d99b306dd99b006e8b4d4d9b3617d09e2d0f52999d69b13ad928ea606b98d730ece1d61d99cd83d03798ec0d5b345d49ca69b36358b669b1356b45d48d5a5a5a0e99d3361e986ad966980
  decide +kernel

theorem part_llrlrllrllrlrrlrlrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ec63b339e1b03cb6707671b1ad39ce1e00f89d99b380eccc7761f06f06b4e763c1ec01e8f2790ed68766c763b06e3b03b398e9d0e67007666b43d4793c80e7334d9b05d6c2763c3731d9b0393a71d8f30474e6730bad84e71b1ce61b3636366c19ad8d6c359ad086d9b0b9b336684e66d47633a1d38bb31e610d6cd85ce67309b336663935b1d86ccd8db041da38e70eb934dc9b03399d4e1d56cb93504d69e85d3239c6c76619da3a39d83b2d935a369b40c6cd8eb0ce5cc756d3043699b1b86b63866d4db0dc26cd366b435b30b5ac51b3398e4d6c7661d3a84da71b3866d35366c356cd080
  decide +kernel

theorem part_llrlrllrllrlrrlrlrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6bc4e766c6cc3b34d606ce66c3399ab5876336a074cd9a733618eccd8d5b078ce636a701cecc79839d69b0eb36039e4c7671b383b3635b006b3a70e71b1d9870d666cd8eb0c3ac72ce9d41e3659c0eccd875a1b62da8e94753671ac47663a3b618eb1d600
  decide +kernel

theorem part_llrlrllrllrlrrlrlrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrlrrlrlrllrrl part_llrlrllrllrlrrlrlrllrrr

theorem part_llrlrllrllrlrrlrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrrlrlrllrl part_llrlrllrllrlrrlrlrllrr

theorem part_llrlrllrllrlrrlrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrllrllrlrrlrlrlll part_llrlrllrllrlrrlrlrllr

theorem part_llrlrllrllrlrrlrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7d871d98e9e06e363ac7981d9b1d6c7035b3878f3680dd663ac1d62e60f38f21d39b1da701ba7439763c00fe61f380f981ccf1c7839c74e360d738e706b9c7381e2da8d7621cb9c73835ce39c0e96c6b73200d7c2793396c35d6270e6c6d30ec9c6cd39c6c31d4cd9b3611e8d6c98e6d98c1b36398d9b1ce01e7cc0f0f6707c71b360766c6d0f278d7638075b383b3636d00d6c6d86b4d86b635b0e5a6c1d3a674e0bc4f45a359ccd8673ad609d9b0b90d9b46cd8d803cd8f81ec6e4739c1cc1d9b1b8dd81b36371bb00d737383738e7039e31b6a0ec6e4737381ce639b0079b4731ceb0e7436e035eb09b635b0d69b0d9b61b4d836c99acec2758b91cd98e721b36398d9b1cc00
  decide +kernel

theorem part_llrlrllrllrlrrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrllrllrlrrlrlrll part_llrlrllrllrlrrlrlrlr

theorem part_llrlrllrllrlrrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f42
  decide +kernel

theorem part_llrlrllrllrlrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrllrllrlrrlrlrl part_llrlrllrllrlrrlrlrr

theorem part_llrlrllrllrlrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllrlrrlrll part_llrlrllrllrlrrlrlr
