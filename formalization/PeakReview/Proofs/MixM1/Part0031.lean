module

public import PeakReview.Proofs.MixM1.Part0030

/-! Mixed root 1, leaves 609000 through 628290 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrrlrlrllrlrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x78be9e07ba03e27e63ce06ee0ece61ac1de7036799b0f33980396cec783b1c738ce6c439d9c3b81dc3b0e59ce3800f85f3798ecd80fc80df9e07b607938ee1e38c1e9e703766c1e63800
  decide +kernel

theorem part_llrlrlrrrlrlrllrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrlrrrlrlrllrlrl part_llrlrlrrrlrlrllrlrr

theorem part_llrlrlrrrlrlrllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrrrlrlrllrll part_llrlrlrrrlrlrllrlr

theorem part_llrlrlrrrlrlrllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7a743d3a0ee1b66b41d8db40f63b07a760763ce0d9b61b3e303b86d9b3600dd8ec1b36366c3669b3606ec79c0d69b361ab6606e71ce1d3b0f87036cdb0e71b60356a6cb646cb4f1972c86cd68d6ac0799b386cd8d9b03b70d87ce1b9c06cd8d98d9b1b3603b398d99b381d9b0ed8d836669b363580dd8ec3b61f0379c1ee0f3601ce366c73c61e70d8f361f006cd3c64f19b1cd8f0c39b1e16cb26ce6c39b0ce6c71b310d6a6cb646cb3c65803e743738366c3d3b06e9d078dc3606db38d9d06dcd80db6731b39c0db3a367403c73626d91b8ba4e586db0d69b361d0f1cda2369ad85b3399a89b62da900
  decide +kernel

theorem part_llrlrlrrrlrlrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlrlrllrl part_llrlrlrrrlrlrllrr

theorem part_llrlrlrrrlrlrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrrrlrlrlll part_llrlrlrrrlrlrllr

theorem part_llrlrlrrrlrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b9c3d9b0ec3ce365b341d9d40f3b0759b075b36366c0f3c356cd006d9b1d9c3876363b68d5b307980379c3e07d8ec1e707b36399b03ccd9a6cd807c70ed8ee03dc731b8e701d6cd8e66c00f70dc3d3b0d99b360771d40f3b06e707c786cd8d9b03b4db0d66cd000
  decide +kernel

theorem part_llrlrlrrrlrlrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlrrrlrlrll part_llrlrlrrrlrlrlr

theorem part_llrlrlrrrlrlrrlllll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7d0bcd8db0d9b60e71cd86e6c07c2db1b46b51b636c3681ec3a798763b3603d3b3036c761d31b636c36c740f276707670f60738e74c1e4ecc39c1b5335b346c072d666b43671d383b3871d9b0d61ad1d9c38da1ad986d8db0d9b3436d86d830799a78c3b6368d83ce639b0e6c6d836ce61cd39b01f0b9b1b61b358736366c39b00eb4d8759a1e33366b469cd8d43671ad4e00
  decide +kernel

theorem part_llrlrlrrrlrlrrllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7b8f61bb039ecdc01ec75b0763b41ce39874ecc3b875b039c738079c6cd873c3761bc03978d98dc8d70ee1c78d98739c4d807a71cc6b46e3b1c36835ad358da6b40d6cdc8d8e66c6b07adc0dc798e0f474e0d99acd01fb063d3b30e63c0f3c3e706ec0e7cc379c01f38766c1dc358734d1e4ece0ecd870e71cd00ee338769b07b871cc6b474e39c3720f85cb4d939727200
  decide +kernel

theorem part_llrlrlrrrlrlrrllll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrlrrrlrlrrlllll part_llrlrlrrrlrlrrllllr

theorem part_llrlrlrrrlrlrrlllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f89e9d1d8c61dc670ecd81f40f999c3b3366c0ec9c766c3a0f479380
  decide +kernel

theorem part_llrlrlrrrlrlrrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrlrrrlrlrrllll part_llrlrlrrrlrlrrlllr

theorem part_llrlrlrrrlrlrrllrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x75ce0e761d8ee03a74ec0e9d1d99b3819b38d9b0ecd879b03b36371b0e71b1ce39c03b1d9c1db1b1b339c6c00f5b23b330cece31b61e307ce366c1db1b3701d9b1d83cc6cd8f01d9c6ccd9b03b331d9b1d80766c7435b31da30dcc6b0eccc7b1d81b98dcc00
  decide +kernel

theorem part_llrlrlrrrlrlrrllrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74ec3761cec0e9cec0ecda70766d81d9b1b8dc1b3639c7380763d383cb66366c6e3600ec6d8770f079c37383c761cf01d9b60ec7360f386cd8d9b8366c7603b8d9ac1d366d81e4d9b1ce3706cd8f3800f9c6cd83b8d9b03b36387936c60f2d98d9c6cd81d998ecd8ec03b36386b98f1874cd61d9c63b363a0f474e807f304e9b370763706b670d9366e1876c6cdc0e9b39b03c9b36386cd9b0db181ce366c34dc6cdc18d5ad50d6cc768c6d38d9b0d86b4da00
  decide +kernel

theorem part_llrlrlrrrlrlrrllrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrlrrrlrlrrllrlll part_llrlrlrrrlrlrrllrllr

theorem part_llrlrlrrrlrlrrllrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f8783738f66c3673603cc7ccd9b0078e39b1d9b61cd81e38ecd9b0d9b6003ba7b3819e63ad8d9b1cd80f31d6cd8d800
  decide +kernel

theorem part_llrlrlrrrlrlrrllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.l (by decide +kernel) part_llrlrlrrrlrlrrllrll part_llrlrlrrrlrlrrllrlr

theorem part_llrlrlrrrlrlrrllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7bd08be173a3b2d9c0c7a79879c387d03d9c38db60f181f40
  decide +kernel

theorem part_llrlrlrrrlrlrrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrlrrrlrlrrllrl part_llrlrlrrrlrlrrllrr

theorem part_llrlrlrrrlrlrrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrlrrlll part_llrlrlrrrlrlrrllr

theorem part_llrlrlrrrlrlrrlrllll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1e8f83adc1e6c0f87ce0ece6c03b8d6c1d8d9b07934e66cd868766ce0f3a366c0ecd8c7936035669b368b99361ad9839c78d87c38f361bc076393718d9b617388ec6cc770e4738d66c34dc736106ad98e0db631e70e4766c339c6476718db630e99ad9b0c1b38da366c6cd81d27633c4e70f3872770c738cb83999ace3830e7ce06799b360f2c766c60f47960738d9b0b66d84e635b319d38d9b09b383999b38da07b0f83b8e6b079b03d3b07b383b8d9ac03cda366c1e6371e0798d8e9c6ccd861e71b360ecdb0d9b03b1ad98e60399a6e35b0b8e61ae607966cd8c39d30f2c70e6c6b61cdb035b4c63a73631da70d91cb3358766c63c9b3630f26733306b358db0d9ac6d3606d20
  decide +kernel

theorem part_llrlrlrrrlrlrrlrlllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e4d9b1cce61ad3968e669d8bc40f63b06cd8d9b0d9a6b3580d73c3e1d0de87ae0f6806b4d4da6b0d5b30763c39c7347c38f270356b34740f38e70e71ec3e037278c79c2db11dc6d0dcc3cc69e70c07c6366c738e61ad3c5a3b19c9cdc2f101e7ce1d701f980da762c7938e961b3359ac0e67b0f83b31e60e7b81ecd83b301ad3635a6c365b300
  decide +kernel

theorem part_llrlrlrrrlrlrrlrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrlrrrlrlrrlrllll part_llrlrlrrrlrlrrlrlllr

theorem part_llrlrlrrrlrlrrlrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7dd070e9fc474e1f03bce370767380f8f0766c1acf1c60fc6738dc07978f039c00efc8f270c0
  decide +kernel

theorem part_llrlrlrrrlrlrrlrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrlrrrlrlrrlrlll part_llrlrlrrrlrlrrlrllr

theorem part_llrlrlrrrlrlrrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7cf47c0fb03b361e7074e91d9b360ec7901e6731b8f870734ec5e23b38747633b101e71b1e63986d6c4d8e66d03bd9b03e81b35a399af10d9a6b2cd807c4f4ec39c3c0ee3d87c0deb601ec761e3c1ccdb21d8ecd83b1c7300f8e3c399cc1f1d1b478f0e706d358e69b401e9ad26b4763a39a1b36368db1b037cc19d9b383acd6c60f581b35c2d9b1398d7319b366c26b83999b38d035ccc6ccda6391d6c738c3b1c3ac760e731b61cd0d6b183d8cf0db1b07a6b98c6b61d8ec36c1b3635a36c6c0766c6a3e17331ab35a68e9c00
  decide +kernel

theorem part_llrlrlrrrlrlrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrrlrlrrlrll part_llrlrlrrrlrlrrlrlr

theorem part_llrlrlrrrlrlrrlrrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d8db0f870ec77073b0de03b37074db079c366c6cdc1b363b01d9cda0ecdc0e9b36371b8366c6e370036c6c7386d8db0f870736c39c3ce1b9c1b36336c60e6cdc1d8dc1e63738366c761b363803f42766d83b1cd83cc6cc6b6c343cda359b30767360766cc783ce1b630366ce1a6e366b60c6cd8d9b0b66b1e11d399cc6399b6361b0e5b319b36366c301ba79c1f4e0ecdb01e4eb66e00f19b1cd8b91d8e6c3c63673687273621b370b6c4ea70e6d1b366c1a6ce6c26cd98ec2ea00
  decide +kernel

theorem part_llrlrlrrrlrlrrlrrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3639c36c6d87383786c79c3ce0e6c66c879b0e70f279c1b36366c39b180f3398d9c6cd81db1b0f636c0d9c6b1b3636680f4f61ec0fb01e33636c5c8dcd878c79d0e4e6c4366e16d89b8cb651ce369b60cd9b61366cc733616d8c81cbce1c79b0f81e4f383dc1e6c0359ad1b34f16872d358e6c5e26cad00
  decide +kernel

theorem part_llrlrlrrrlrlrrlrrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrlrrlrrlll part_llrlrlrrrlrlrrlrrllr

theorem part_llrlrlrrrlrlrrlrrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7b1d83d8ec0ee1e1b3e30e679b1e01d8ec36746cf300f85ec76072e6c766e1b60738eb69ad81d9b803ce1dc1cced8e0e679b87800
  decide +kernel

theorem part_llrlrlrrrlrlrrlrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrlrrrlrlrrlrrll part_llrlrlrrrlrlrrlrrlr

theorem part_llrlrlrrrlrlrrlrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6f8f63b03ec06b9c76c781ce3e6d079b003f1f30f6d01be600de361f076c3b60ece366c366c6cd80e761d9c6cd80763b0f1c3a761f0f03cd86f079366c6cd873635b01d9b83cd83b36371b0d9b1b37001ecd8766e0799ac3b30767383ce359ad01d9a63a6d239ad88eb366c61d8e03f4276c398ec727623b39b079b076c63b1c8367319b3709ce35b0b874d6c63674e1a35b319b38d6c201d3c6f03b8374765b3819d71b360ecd8d9b0d9b1b8dc039d87671b3371b003e8eb60ceb1c7c07b39c1d9b81e718e9b30767383cb58767181d9b18d69ad236c6c3b2c766c61cdb000
  decide +kernel

theorem part_llrlrlrrrlrlrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrlrrrlrlrrlrrl part_llrlrlrrrlrlrrlrrr

theorem part_llrlrlrrrlrlrrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrrrlrlrrlrl part_llrlrlrrrlrlrrlrr

theorem part_llrlrlrrrlrlrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrrrlrlrrll part_llrlrlrrrlrlrrlr

theorem part_llrlrlrrrlrlrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7f983b87b3639b00deb670035f8f07b36366c07a760eb669b3601e70ddc7386e39c03d8ee07b36366c003fa11f63e6e1cd80f8e1ecd8d9cc037cc1d8f71ce1cdc000
  decide +kernel

theorem part_llrlrlrrrlrlrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrrlrlrrl part_llrlrlrrrlrlrrr

theorem part_llrlrlrrrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrlrrrlrlrl part_llrlrlrrrlrlrr

theorem part_llrlrlrrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlrrrlrll part_llrlrlrrrlrlr

theorem part_llrlrlrrrlrrllllll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x756cd0e71cd1ce39b063d1ccd4e71ad08f1e16cb6627339a2ea43b36371b0738e70e71ce0d5b21d96cd0e71b34738d9b070738ea3599b34d136c6d85b2d9883a3666cc59ad2c6ac6ccd399a6a2d6a58e66b3163a55a1395ab6626cba46b52b47a8e66a738d6139c5ab6623666cd1749ad4a16accd6966988
  decide +kernel

theorem part_llrlrlrrrlrrlllllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1bcd683783b1ad8e7309ce9b443766c6cd81bb5a0769d8373879c1ad43b1ad8d9cc20d972b4d0e6731ce3670746b34d9a6b09b36366c2d5ac46ccd99a2d36a58738e6c39c7360d5acd0dc9b1acc6d93723659ac18e6731ce3670746b33669b08d9b1ac6e4d8d9a174e89b336668b41d0
  decide +kernel

theorem part_llrlrlrrrlrrlllllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7ce639ce03766c6cd80f8e1e3c359a6cd3581e9d83ce1e706b503f3879c07b398d9ce01d3973635a39c6cd80f63c1dc3c359a6cd358035ad172729ac6cd8d9cc2d5acc4d6b45c8ea568373879c1b34d4d9b1ad078e36c8da6ad0dc78d61cd39a0d5b21ce39c371ce0d5acd0dc9b1acd1b64dc8d966b0706cd8da6c3c6c734da0da8e9c66d3a3684d9b1ac6cd8d9a16ba621dc3b8366c6d346cda36d89b40dd9b074e1d9b0e718e687b383766c0f3872c766c39c6074cce6c59d1839e386e781b34d6366c6b41e3998db239a6cb0ec71e39c61cd359c0d6c0f7078763539a1f383c371cd06cb65998738ccda35ac39669b46cda0c6cda369b0dc6c734d8368dac66d3a36841ab5660
  decide +kernel

theorem part_llrlrlrrrlrrlllllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrlrrrlrrlllllrl part_llrlrlrrrlrrlllllrr

theorem part_llrlrlrrrlrrlllll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrlrrrlrrllllll part_llrlrlrrrlrrlllllr

theorem part_llrlrlrrrlrrllllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6f35a0dd83b1b63cc278e9b610f66c6cd81bcd681e9e0ee1dc1ad43b1b637308365cacd0e6731ce39c1d1ad34d9a6b09b36366c2d5acc46ccd99a2e935a946e39c39ce0d5acc3726c6cd1b64dc8d5a6c1c399cc738e70746b34d9a6b08d9b1ac6cd8d9a16ad989b336668ba41c366c6d93721bb0d8e74db09b641d46b5a2e4e5358d9b1b3616ad989ad68b91ad4ad08db2d9a26ae91ae4ad1e8e66b1ce35a136ad9a2369b617526ad9285ab2d6a59a9a26ad34dc5d26a6b0b5a90
  decide +kernel

theorem part_llrlrlrrrlrrllll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrlrrrlrrlllll part_llrlrlrrrlrrllllr

theorem part_llrlrlrrrlrrlllrlllll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6e3c7839e3c0da6c6c6d4da3660e6731b3668734e6366d0753839c6cda1ce3c6c1accd9a61b4e8da399b46b5830d9cc6b1b8e63661d26cb9598b646cd3399b1b433a94373c1e706e36c8d98dc6e1ccd81b4e68e66c371cd1ce360d96cc6ae606e3c7839e3c0da6c731b4da370399b46cd68734e6366cd075381b8da364f1b47388d5b26c3699a6d368d8734dac18e6731ad86d398d98749b2e9598b640
  decide +kernel

theorem part_llrlrlrrrlrrlllrllllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b96e371b4371e3700f2770f0f1e1cd39873c369cd00f1c6e3c6e0dc78f01ce3972371cb90e71b1d33668738e39e46d80770ec39e1b6361ce371b40e9b4736a361e3a39c6c1b933636c9b46c366b1b5a00de73c1b9c06e5ce369b4371e368079cf06e70367391b9a1cb939b51b0e5c9ce380f1c738f1b4371e3701ce39c639c738c36a6d1b1ec368da9d06d9a3ad800
  decide +kernel

theorem part_llrlrlrrrlrrlllrllll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrlrrrlrrlllrlllll part_llrlrlrrrlrrlllrllllr

theorem part_llrlrlrrrlrrlllrlllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8fb1d81f3639b01bce1e7073358e71ad03a739c3738365b3407d8f03db1d80ddc3b0e71b34738d9b01b73879c1cd3639c6c00
  decide +kernel

theorem part_llrlrlrrrlrrlllrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.l (by decide +kernel) part_llrlrlrrrlrrlllrllll part_llrlrlrrrlrrlllrlllr

theorem part_llrlrlrrrlrrlllrllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f638379cf079c03dc3b079c3c39b1ce31ce39079cf06e703673686e706d3939d1b0da72738e00fb1c1e4f39360f70ee079c3c39b4738c738ec403b1e1e3c371cc39e1b8d81e370e69c8e786d39a0d9b1ad1cb6366c079c3ce0dc6d46cd878dc399b0371cd872d86e370e5cc1b2d98d6c073c369b439c6cda0d96a6b4d90db26d1b1b5368e61d8f07530dc6e1cb478dc39721b3561b4cd369b46c369d60c1e786e370738f1b80f1b368736c1cb9399c3972738c0ee1e1e3c399cc3c786d39a078dc39723c786d390d9b46cd47336366d00e71cd878e6c1cb4d939727321cdb0e70f1ce0e6365ad31b078f0e5c8e786d390d96a6cb64369b46c6d8da398768ec1d4e00
  decide +kernel

theorem part_llrlrlrrrlrrlllrllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ae7e381b9738e70dc7380dd8f0e71cd1ce39b006f4376738739c06e71ce39c39c73800
  decide +kernel

theorem part_llrlrlrrrlrrlllrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlrrlllrllrl part_llrlrlrrrlrrlllrllrr

theorem part_llrlrlrrrlrrlllrll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrlrrrlrrlllrlll part_llrlrlrrrlrrlllrllr

theorem part_llrlrlrrrlrrlllrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1fb87607cf61f039e8f6006f8e0f878739c3ce1c6b4373874f3836681cf98e0ddc0dd8738ce718738dc1b39ce30e71ae007c8fcf41dc0367e6386f30e687c3673603d878739ac39c6b4373879c38d6800e7e381e1fc3e07b4db00f47e70f803e38e71cd86e3c701f0f0ec761b358e66cd01cb71cd8739c0e66b4738e6872e34e671cc0ec7878e399c39c6ce606cd4d9ad0d5ccc07b3d87839ec3d803d8f0e71b361ce3c6c03cf1c37381b8e6c371e383cc6731ce1b398d6701e38dc7361b8e70399ad1ce3668738ce71d000
  decide +kernel

theorem part_llrlrlrrrlrrlllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrlrrrlrrlllrll part_llrlrlrrrlrrlllrlr

theorem part_llrlrlrrrlrrlllrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7b878373877078dc399cc3c78733980f9c3ce06e3c6e0e78f0369b46d3a1b8da39c7403ce1e7078f0da6c39e1b63681b8da37266cd8371b46cdc8db03666cd1b2d9a81cf1e0dcf0366c6cd1e363668399b1b35a1b4e6366cd06b64ea03c9d8f0f1e1b4e61cf0dc6d01ee1e0dcf079c1b8dc399b43c6e1ccd80770f0e786e36c1ce371b603c6d1cd8d873c39c706d933636c9b46c39ad1b5a0373879c1e38e66c3c786ce606d39a3c99b360da6d1b3c8db0365b346cb668039c6cd1ce366c1ab51caccd59d189b36399ac335b11accd698b35a94738e6c371e38359a6cd360e6746d4733635ad0639c6cd1ce366c1ad47533a7188d9a71ccd8d867529accd662c0
  decide +kernel

theorem part_llrlrlrrrlrrlllrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6f9c0de83da6d81bb074d9cc739c1b50e6cd8d9b087b636c0f69ad03739c3738365b341dc36731b8e707500
  decide +kernel

theorem part_llrlrlrrrlrrlllrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrlllrrlll part_llrlrlrrrlrrlllrrllr

theorem part_llrlrlrrrlrrlllrrlrll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x739e0dcf40d9b1ad1b36a36683cc6c7346cda1b8e6c35b06ba60e71cd86e3c706b34d9a6b07335636a399cc6b5a0c371b46b46e368e6686b46cb64d689b4d8e369b1ac33a50f3877078d8d9b0f1b8733606e3a6c396c371b8734e436b19b368d81cf1e0dcf036c9b1ad1b36c8d9a0e6c731b35a1cd8e6366c1d4e81e370e69a3c786d390d9ab0da669b4da361b4ec18da7346b1b8da35a1d26ad9357220
  decide +kernel

theorem part_llrlrlrrrlrrlllrrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ee3c6e0e73c03763c39e1b8e68738dc6d80396e3c7839cf01ce369b4371b4da0e69cc7336c1b4e68e6e46c0770f0e71b8db0738f1b80f1b8733661cf0e5cc1b36c366b4399b1b35a00ddce1dc06e5b8f1b839e3c01dce1e703673686e706d368e71c366d1ce3039c6e3c6e0e73c0738da72371b4e439731d335a1cb939e46c00
  decide +kernel

theorem part_llrlrlrrrlrrlllrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrrlrrlllrrlrll part_llrlrlrrrlrrlllrrlrlr

theorem part_llrlrlrrrlrrlllrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b38fb1e07d8ec06ee1dc1ccd639c6d036e70f38365b3407ce0fb1d80de3c39c734738e701bce1dc1ccd639c6b400
  decide +kernel

theorem part_llrlrlrrrlrrlllrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlrrrlrrlllrrlrl part_llrlrlrrrlrrlllrrlrr

theorem part_llrlrlrrrlrrlllrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlrrlllrrll part_llrlrlrrrlrrlllrrlr

theorem part_llrlrlrrrlrrlllrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x73d0f0f987e66e01cfc701e5b8e70d9e380e5d8f0d9ad1cce680f3c70e73c07339a371cc3b169b1d33b136078e39c6ce986e39b0366b1b35a1aad69a03e7a3c1b9ec01f1c6e39b0dc78e01dbd0770367c3873d8781b3b18dc39b1ac0ece70e78e07335a371cd0ec5a6c770ce4e60037d87c0f9ce1b7007cc3f387c01f9d07b03f47c0f7403d87c1d3b0d9a6cd606ec3760dc6b581d8ec39c72d1ce3b19c83666cd1b50db1b61acd3669ac1b521e38ec786cd68e66cd03d87b074ec3669b3580f1e1ce36730e7873606cd6366b4365acc1b63b0e6c6b8738e668356cd1b400
  decide +kernel

theorem part_llrlrlrrrlrrlllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrlrrrlrrlllrrl part_llrlrlrrrlrrlllrrr

theorem part_llrlrlrrrlrrlllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrlrrrlrrlllrl part_llrlrlrrrlrrlllrr

theorem part_llrlrlrrrlrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrlrrrlrrllll part_llrlrlrrrlrrlllr

theorem part_llrlrlrrrlrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1f66c6b1b3636681eb2d9a681e71ce1b8e70750f38e639c73821ecd8da6c366c6cdb203d9b1ac6cd8d9a03e39c39ce0d65b34d079c738738e707500
  decide +kernel

theorem part_llrlrlrrrlrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrlll part_llrlrlrrrlrrllr
