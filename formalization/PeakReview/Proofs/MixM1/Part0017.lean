module

public import PeakReview.Proofs.MixM1.Part0016

/-! Mixed root 1, leaves 332800 through 352302 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrllrlllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74e370ce9d1b1b3a39839d3a1ce61b1d98e3b347580ecd1bb341b3633b362756b01acdd0d9b176718c1d38d66ecd0371cb37406cd3a6686cdb23b361d686e8d8d6c366c740e66ba35366c5ad20d9d99b360ead41b35ace86b40d7303ce16b2d359365b26cc8798b5666ad3541d8e8f18ea74730e9c768ec0d5ab0e99b1ccd86ce9d070371b878e1ab99a1b63a363a1ad8e975a435a6ba0e71ae1b635c0e8d6acd694751cd59a36d3411ce364e718d56ad0d9a9b31d0e99b1b2d4738e6365b216cd34e66c6ad420
  decide +kernel

theorem part_llrlrllrllrllrlllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrllrlllrllll part_llrlrllrllrllrlllrlllr

theorem part_llrlrllrllrllrlllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7cc4eb43e370bce11bcce63c1e71b180f30
  decide +kernel

theorem part_llrlrllrllrllrlllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrllrlllrlll part_llrlrllrllrllrlllrllr

theorem part_llrlrllrllrllrlllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x74f2771e89c0cde19ce398e71cc273398e369b91d3a1b4da369d06cd8db01cf0f1b83c78dc0d66cd13b347cc1e8d9c756cd01cdd0e65b81d66d0e7b30371b7407334e99b0781cce4e63669ccd84e786e1e3c1ccd8d99b075b039727389cb93b11ad26add0d9b1764355b1ad8bac839c6cadc1b8d975035ac3079c7384ed368d9c39839e19ccd8e71b09d38dc3369c74c6d3c39c0eb580d7336276c74730e872e4d8d66cd139c6e1ce1b34e66876a00
  decide +kernel

theorem part_llrlrllrllrllrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l (by decide +kernel) part_llrlrllrllrllrlllrll part_llrlrllrllrllrlllrlr

theorem part_llrlrllrllrllrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7b31c7671ce13b6368d9b0d073a8d738e62766c6ce0c1ce39d303da6d1b360eccdb1d1b03b3335a6c9b3076666b4d36603b33986b59ad81d99ab360eb3a03d91e4f21d3b23b27500
  decide +kernel

theorem part_llrlrllrllrllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrllrllrllrlllrl part_llrlrllrllrllrlllrr

theorem part_llrlrllrllrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrllrllll part_llrlrllrllrllrlllr

theorem part_llrlrllrllrllrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7a38b9d1b1b4e83761b1d633b1c0db1d8d86d8da1d36c373606ccda746c1cceb471b38e8d6435ab359439d9b0e1b59a0d754c0ec66b4d68d9a935a72d1b21d335699acd6341b366c3b360d66a69ad358d550db347687540e71ce1ab6474cd8e86d368e636c6d1ce0e8ea66d9a3a11b364d8d56b4b0d99c4d9b1ad26cd8d691d1aada620ece31e9c6c1e370cda6d1cc6e368e6d039d386d86c6d66a38dac74075a6c9b30eb34d983b19d2d35a366a935a74b46c873359a66b358d407972365ad836c761e386cb99a1b63a370e8396acd872d686cd4d8d55b34b0d69c603a5674a99b2e668ba4ea53556ccb45d274a350
  decide +kernel

theorem part_llrlrllrllrllrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f1c6e273c343c69c6d8db0da6d0dcd8736c08f368e7139c738878f0e713ce1c8da6d1b4c6d8da369b410e671ce2cdc5878e3c70b9b46c7368e704738d39c68e6673893b1b61ce878db0e741b3369c6860f8ce61dc6e191e71b89ce390f1c9c6d8f1b0db1b4371cd86e36c0872e59ac36d3c39c2399b1ce2e7126e3b0f1c369b1cc6d3639c0c0e669ce8d856cb699a2d46ad98aea51ab351ce8dc39c6e0b369b4731b8da39c163a71b1d3a3985733369c6c2d6c4356b92e474ad40
  decide +kernel

theorem part_llrlrllrllrllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrllrllrlll part_llrlrllrllrllrllrllr

theorem part_llrlrllrllrllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e670ef1c643b271cb59b0dce39883a71d98e0e59b1b26ce39c2d1ce38ec70b369b46c6cda398586cd8b54d74b06cb536b48e665ad26ce39c3a8c36666c6cd9603b38c7a66c1d9a9c3b3381e5c8d96b35a0d6ce359b0759d01e8e9d0f51d93a06b4b5a4d5ccc5d2359b1749ad58a359ca8e6a6cce62d691b2cd53566c5ad21b353567280
  decide +kernel

theorem part_llrlrllrllrllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrllrllrll part_llrlrllrllrllrllrlr

theorem part_llrlrllrllrllrllrrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x75a3760d9c6b47c4eb40e6c6cd8ba983b346dd6074e6e036674cd839c75a38d9c746ce21b366b4b41b3b361d839cc1ae98371b16d9b1b386e360f41d8e3b1d0bb4e34da6d1b4c1872d8bab66135c97a886cd8da3b362756cd039d86e16dc6d1b4d686e3683d0366c5e6631d3398bccd35b1b041ad46cec751d8e85ad89d33ac70ba43ad8ac3699b3635b0d9b136cd1d46d8e85b336621ad9b16b49ad8ba40e83cc79876c760eba0764e8f498798f23b647681acce55a6a1d336366c3a674c3a8756c38d8d666cb0ed3875c1b1e938d838d9a6a6cd8d9a10d69ad2e46d3a1b8d5b0d9b41d1b59a8e36b1d09af44d8d8d75a27a2f521ad30b97a54c474cd8d9a4e71d31b22d9a66cd8d44d9ca69b363545d520
  decide +kernel

theorem part_llrlrllrllrllrllrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd362ecce6135b175733423a5e26d0d99d1d3c1b362ecd8d8d9b061acb935b175a20e8dd33a62d6935d4c51e951b3671d1ac9d33a62d6c436b4b4e9413a5ea26d1b1cce70bb3366d1b04f5175b308e97a27417a54cdaea62e93a51d08eb6619b1ab365a1da6d83ada0eae6863d266ac1d1b34d4d9b1b3426cd395399b1b2ce50b6a90e669ad368d85aea989ab662e91acd335a6b1aa2ea93aa50
  decide +kernel

theorem part_llrlrllrllrllrllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrllrllrrllll part_llrlrllrllrllrllrrlllr

theorem part_llrlrllrllrllrllrrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7cc4eb43e4e3b361e66c770e03d4793c87635ab60f638771b1b00f271bb30f27901aeb35b07375a06e35c6e0764e3b1e079c6d1b360ecd8d9b03a9d46b66c6cc4d6b483a74753a803e3c2ec4799b18f33630733ac7a1ccd6c375681b635974c1d9b0dd43b1b606cd8e71d93836763b00e731738e99d5435c6ba0dc6dc1b36701ea71e4c6b4d5687538d9cb400
  decide +kernel

theorem part_llrlrllrllrllrllrrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e62ec7875a3781b58d968758f436d81b399ce0dcc0e7173636750d69ae0e71b8d701e71d31ad35a1ce366b40371e4ea1e8cdd5a1b06e3d61b06ce2e98d6c5d734239726d0d6b46eb06cd8e3b8c61b2d35a5d6883cc678c73361b3a63a9c74c0733791bb358d9a039ba1bac36b5a039ba1e8dd40ec5d691e8b1b1d33a8eb45d5a90d71ac0ec71ab36539563c99b1ad39500
  decide +kernel

theorem part_llrlrllrllrllrllrrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7c9c7670eb4e6073a636b5a1ec70f63807938e753a035d68db38ec0dc6ad83a71ce0f363b075a741d4e8eb362741d3a39c03f3067666cc39c6b5373879c03b4738dc2ecd8e6cc03733626d99b3611e66c3b34cdc683b33661d56cd300f33875a78e0766cc39c6b6639b361b9c01b5ad0db98d8e83ce1d99b0799b60ecd8d371b001e63a8e66eb0f31e603c730e671d1d93d06e362eccd366c186b4ba4e97a8875a3760d9b1ae46d9b18eb50356c6cd8bad10766c69ce3635a0eacd9a6835accd9a6c1ae83671ab649ce31b36366c335b443ce368e6c1d9b1ad81d9b1ac6e36366c0eacd9a6a06b666cc4ec8ec746ad9989d8cc00
  decide +kernel

theorem part_llrlrllrllrllrllrrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llrlrllrllrllrllrrllrrl part_llrlrllrllrllrllrrllrrr

theorem part_llrlrllrllrllrllrrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrllrllrllrllrrllrl part_llrlrllrllrllrllrrllrr

theorem part_llrlrllrllrllrllrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrllrllrllrllrrlll part_llrlrllrllrllrllrrllr

theorem part_llrlrllrllrllrllrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x73d0f1e0e79c0d9a7336139cc737606e8db362366c1ce39b0dc6c1d38e63727474c35a6cd03d871b8dc1ec38dc6e06b531b575ac0e65b0e65b1b362ec43ad1b38f34d81b7a06ade8366c5d30359b34350e69c9ce26ce4e46b366275a3760d9c66f40d5b1ad2e90e9c6b37581b8d5b0356cd0f41ce2e7139727388cd9b17631ad8bab98874bc4d86cd8b6366c5dc6e10d69749b4bad2066a0
  decide +kernel

theorem part_llrlrllrllrllrllrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ec3d8371b839ec1e370359b344e6cba1cd6c5d81b56d136d2366c1ce639ccbb036cc9b66c46cd81b33a66c36a0e6c6e361e38dc6c19ccb6371762369789b4356bc1ce2e986cd8ba635a5dc20ea350e5c9ce2734e4e711d26cd8b4d6976235a74399c6c6cd8ba46cb4e9788331b2d939973233699a6b4bb13970e985b20
  decide +kernel

theorem part_llrlrllrllrllrllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllrllrllrrlrll part_llrlrllrllrllrllrrlrlr

theorem part_llrlrllrllrllrllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7e9e701f40f3d83d9b0d9b20f1f38700f70e1dc74e1e2f846e37b081f3c1e703e1e1cd98e6c39b591ad83b1d91cf187c36c8da00fe63b380fcc06f8f1383dc3c1dc73b21ec3e8361d38f58600
  decide +kernel

theorem part_llrlrllrllrllrllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrllrllrrlrl part_llrlrllrllrllrllrrlrr

theorem part_llrlrllrllrllrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrllrllrllrrll part_llrlrllrllrllrllrrlr

theorem part_llrlrllrllrllrllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1f13b383e3c2e473ce3633cc603d383c6e16d38d366d1cc1b363565ace341d68dd83671ad874eb40e6c6cd8ba983b361b7581dc39b80d96d334399d8cd999ac86b66b4b06ceb470db0741d8b5a72b1aa6b4d68d990e5ab66983666cf186e61aad959a61ad9a3b086cd8cea3a66c4d5a6b4b91b4c6e3568d9ad05d6336c708d9b1d8746b4e89b36359a8d9b1b35a0b55b33510766c7383b3a358d83c9c74e19ad35c8e98d9ad1b4da073a70db0d8ea66da68e80eb4d93661d666cc1d8b5a6cac6a9ad35a36690e5aad66a603cb91ad68738d8f1c356ccc36c71b1d0766c3d0d9b1d86b551b4e880
  decide +kernel

theorem part_llrlrllrllrllrllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1df1cc780cf1738b67644db16cda21ce338d569b362eb11ad35a1b8d65a366b411b8f1e0e7b03c9c6c75a4e3984e7473d1878dcc8db07639d4376186f44e8d8d65d626f446d3a0da6e01ce4e639c6c73a39c1371b196d334da6b46c2367347389b39a391b3399a2768d8d9c6c369acb43a9c75a37606e356c0d6c8f01e5b26e43b8d8d9b08f866d4f239c366d1ce09ce3c4e35a72eb11b4e86cd72366d07380d6ce39c26da6c6cd846ce4e6399b1ce3984eb1c6e1f06d38d369b1cc180
  decide +kernel

theorem part_llrlrllrllrllrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrllrllrllrllrrrl part_llrlrllrllrllrllrrrr

theorem part_llrlrllrllrllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrllrllrrl part_llrlrllrllrllrllrrr

theorem part_llrlrllrllrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrllrllrl part_llrlrllrllrllrllrr

theorem part_llrlrllrllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrllrlll part_llrlrllrllrllrllr

theorem part_llrlrllrllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7f10bb79c73939a03f207cc67c7270f8dc33b10f38e1cb9b19b63b0dc079c6cd93683ce35a9c03c7c8f279003f20
  decide +kernel

theorem part_llrlrllrllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrllrll part_llrlrllrllrllrlr

theorem part_llrlrllrllrllrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x77999e34e60799ce339c73807c8f9c40fa79c6738c1dc3acd981e636e1c6cd83c6e36371b0da06f633983cc7999ce303a6b66c1d68e6c71ad800fa6b666cd81b96b35a06ec8dd406ce3f307876730d9b1b360e6cd8e836cd8e1b66c43b31ad9b075a8d9b1ad81b65ad0db36200
  decide +kernel

theorem part_llrlrllrllrllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7bce398e71cc0de71b1ce36036cd66b07636e1b86cd80f9cc7306f38d8e71b01bb360e9ccd9ac00df38766733078f1c6d075a371ce1ce706b60dce398e71cc21e63b3339c60ee1d66b03b361ce70db8366c1ce71cc6e3987003e3c3b1b3366c1e66c366c6cd86b606dc6c7436cd8d9b086d6cd83b31b38d9b036b5a1b66c6c6b401b3639c7b0f9b8738078e7b8e01e366c7436b396236cd89b5b10eb51b3635b06d66b11b66c4db36200
  decide +kernel

theorem part_llrlrllrllrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrllrllrrll part_llrlrllrllrllrrlr

theorem part_llrlrllrllrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrllrrl part_llrlrllrllrllrrr

theorem part_llrlrllrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrllrl part_llrlrllrllrllrr

theorem part_llrlrllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrlll part_llrlrllrllrllr

theorem part_llrlrllrllrlrllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ec7436c63d3a18ec761b36c399b381a74e8d9c6ce830f1c6ce31e4c763b0e6738d86ce9c6c0d8e9d86ce8d9b418366b1b361ceb0e75816cd35a3272d358e5a6b43b2a751d953a82d59ab4646b636c36746ce82d69b464e5a6b46b4d687553a8ea7505ab4d68c86d72d1f168753a16a8f58ea34b40
  decide +kernel

theorem part_llrlrllrllrlrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6b7a3961e60e5ad9b0dcc0f387ce1c1dcc3b607e42ee37079c1cf30f0ed9b0dad80e9b38739b076c7807c38d6c6db0dad80e761ec1dc6e03731cda1e3706b61aec37436761aec09dc38d9cc763a1b363b1d80dcd87706d3636730079c3c8fad1d81bb0e3ce03b3636b61d6c07c3c3ba3d01ce33668d9c6ce1b361396b63b1d835a733981db0f0dcc6d6003e46f34dc1d9b1e3807e47cd3601b371b85e708dcce70bad10d6e370ba46b9c7385d68839c5ce3478e3cc39c636b61d6c1d1e3886e539c6cd873361d68ec369b0e71003d85bb1d07cc70f43b9879c0ecf47c83ec7078cf8e06ed68e0d9972da6c0374798f90dc9bc807798ee380f0d9cccc6ce67386a7638e70e506cd8d9d33b1800
  decide +kernel

theorem part_llrlrllrllrlrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrlrllllll part_llrlrllrllrlrlllllr

theorem part_llrlrllrllrlrllllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x79c3c3b1e3e507383ad1d4ea235ce1e61ccda6cd0d9ad981a3d9387b23c9c1e3c1e376643c6eb20f1b81ad35a1e633973863671e619b363ad8ec0c39d31acce71e460d72e4ce99d3846adc6c6cd85cec3670d9ac21ada35ad2d9c731031cb4d4ecd87986b8e50f530bb361d84f32e993476685d320
  decide +kernel

theorem part_llrlrllrllrlrllllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x763a3b1d8366c399e3c1ab58da874e8ec7660c3a71d8e1b26b59b30d6ad60e999d98e20e9d15b8ec39d0e4e9d473a11cab56758cb5035b135b362d1b65ce26c1d53a84
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb6639cce9c0ec71b3b0dc1c366738d875a1b36366c36cda360c3ace71b06b670d874ecd83671d91c0e9e2f11d69ad1b35a1ad35366a06b59b0b67386e1b3c7837606b3588758e71e1ce3c0eacd69a3566ad40eb616e36371c36d87370371ac6e3686db0d9b03a41cecd8d8d9a6c0d72e4d66b10dd9a6c6b4d81d2e71cc736361b362035b1b360e747a7419b3ce0c6cd8ecd4d9ac0ce9d6b0474e36746c3371e46371b38766c6c19b363b34d9b0306ad9cc6cd86ce6366c19ad8db0d69ad08d5d8f62d0db1d68356b46d951ad8d6ab940ba7474ea1b3610d5ad8e35b1c33b1d1d3a11ab6ce1b687386b535b0dc174eb0e760d9b0818
  decide +kernel

theorem part_llrlrllrllrlrllllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrlrllllrllrll part_llrlrllrllrlrllllrllrlr

theorem part_llrlrllrllrlrllllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b9c363b4da3d8e81e4d9e6036796ce0dc0f38f21e4e1d92d96cd84f8e86b67072d3941e58f0fb1c76381ad80ecd86b9536aa2367a70e3706cdc6c1b8d8d69e4b4366c6b4d9a068
  decide +kernel

theorem part_llrlrllrllrlrllllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrllllrllrl part_llrlrllrllrlrllllrllrr

theorem part_llrlrllrllrlrllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllllrlll part_llrlrllrllrlrllllrllr

theorem part_llrlrllrllrlrllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ec3d68366c6cd86ce8d9b40f63b06b4d6c30f387cc707ce0f83c9ce3d3b01db1d83d80dd86f079c7b1c0f31bce801ad639d0d666b4d1cea0763b0e71e70e3c7078e3d3a1f076380f4720f6866cd8d6c36746ce06ec70db1b61b3581ec2dcc799d0f38f4e01cece80da6d46b4d686b4d635a6b436b1d65a03ce1e61ce3cc7b0770e0d9b1d9e60e9c075b0e7440
  decide +kernel

theorem part_llrlrllrllrlrllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrlrllllrll part_llrlrllrllrlrllllrlr

theorem part_llrlrllrllrlrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1de4f20f43f8c2fe3c39c07e3807e47998e9a1e0fc70ee3740fb1872b761d80eccee1c1cba39e1b701d98e71ce1ad83b39ba0d9b0766c763b06cd8dc7a3800f2799e41e663aec780da74ecdc6e0ec000fc8bcde41c0
  decide +kernel

theorem part_llrlrllrllrlrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlrllllrl part_llrlrllrllrlrllllrr

theorem part_llrlrllrllrlrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrlrlllll part_llrlrllrllrlrllllr

theorem part_llrlrllrllrlrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b6cec1b6703bb1d0dce0396ce1b1bb1d83666cc636d8ec1b358c1ba70dce0f626b635b0c6ec70d9c40db361dce1b0734dd8e86e706b0d9b1e4f383580
  decide +kernel

theorem part_llrlrllrllrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrllrllrlrllll part_llrlrllrllrlrlllr

theorem part_llrlrllrllrlrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x79d83ce0e6639c6d639ac1ce366c1b0f4e879d06b6331cec39b347366c0e71b370358366c9cd91ad63a8d5ac6b9b1906d368ead681a6ad3996a3a67953a0d5ab18c74e66367334356a6ad9ce191b33574c8369b47a9d40d3996c9b8e33991ad9b1ad8724f4a8d6cd8d9b439c6c26b9731ae474906ad3996a3aad5a0686ae9d471a4d753ac3743920
  decide +kernel

theorem part_llrlrllrllrlrllrllrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x738e70e4ec786d8f307274e3a7423a7474e86b1e38f31e7036a70e9c74ec18366674da362e51ce2b6c766c1d3a866e8e20e4db2d1adc5a1d3a84
  decide +kernel

theorem part_llrlrllrllrlrllrllrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad4d56ad0c
  decide +kernel

theorem part_llrlrllrllrlrllrllrlllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738dd1b836760e6366c766cc1ad8eb6068e71b63706e366c1cc6d363a9b33670366c759ac0d83d5196cd8d9b4366a6cd9a0d66c6b35a0d6946ae9d1b38e1b399741b35c3a846ad3996a6cb643ad82d9b46ba1b36730e66d981b3a35a9b5a073398d6c30f519733a35c36731b2e60d9c71ab46b98d9b83c98e65b0359c6b35b06acf199ac0e940
  decide +kernel

theorem part_llrlrllrllrlrllrllrlllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8dd8e1f035a731d8e3b8dc0dc766e80356c6ab9c5a8733730d9e70399b398738de3803732d4e65ce23996a78ec362f2641d66ad46b540d69ab58770d9cc3b1b703758e1b391e7583674e01ea36731b31b9c366c7306d8cd3713a7874c6cd8d01d6a9d50e0e6e1cc6ccd9d861b34d69b0e67706cece07a38f5b0ee0367673a006e667a389d34e7861ba37434ecd8791366c69d68f334340eae64d5cc8e65a9b2f26406b366c39e1d8e1e3d0ec7035b1ad35a1e70e6c7c383b86f47c0375c3a1b363c987d1d9b0367663c803738b539c5b239969d3c8b641d56cb51d500
  decide +kernel

theorem part_llrlrllrllrlrllrllrlllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ba761cec0e786d8e740e9ce39d070e71ce86d8dd0d9bc06cd8d5ac6ccd9d01d6c30ee3c1cb746e81b368e751ce83a75b406e3c39b8730e71ce86cd8d9d1bb00e74ce9c1c0
  decide +kernel

theorem part_llrlrllrllrlrllrllrlllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrllrllrlrllrllrlllrrrl part_llrlrllrllrlrllrllrlllrrrr

theorem part_llrlrllrllrlrllrllrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrllrllrlrllrllrlllrrl part_llrlrllrllrlrllrllrlllrrr

theorem part_llrlrllrllrlrllrllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrllrllrlrllrllrlllrl part_llrlrllrllrlrllrllrlllrr

theorem part_llrlrllrllrlrllrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrlrllrllrllll part_llrlrllrllrlrllrllrlllr
