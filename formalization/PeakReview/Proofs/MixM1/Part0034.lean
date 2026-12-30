module

public import PeakReview.Proofs.MixM1.Part0033

/-! Mixed root 1, leaves 667089 through 686779 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlllrlrlllrllll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b360d99b9c37383586cd8dcc798683b3635b077386c3b0d9b03e70f381e9d81b936366c36a6c6b360738d9c6c399b3360ece70d9ce078cd9b1d9b06cd8ecd80771ba0db361e1d3b383671d9c00de70f06e7075cc7a0f33b3836703b8dc1e2d9e61aec00d6a6ce561b4d9aa81e9c3b0d9b1a6cd8d0db386c7a6d0f38761bb0d9d80f38763b0f4e806e70dce0f387633746e079c3b1c6e3806cd8e90366cd86d9b06cd8d9a366c6cc1b366c36cd8366c6c9b34d41eb9838d9b1b361b36366c0de31b9c1f18f38e0f8e1d761b8074e9e4f301b6a366c6d40f4c761b36366c366c6cd81b98dcc3cc6bc7074e5ce0366f2360d9b00d9b0
  decide +kernel

theorem part_llrrrlllrlrlllrlllr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ec760f4e83b1d86cd8da366c6cd81d3a366c69b38d80f49e474e8d9c6cd8738d9b03a71ce3639c6cd803666c72cd3660
  decide +kernel

theorem part_llrrrlllrlrlllrlll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrrrlllrlrlllrllll part_llrrrlllrlrlllrlllr

theorem part_llrrrlllrlrlllrllrll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b358d66b0
  decide +kernel

theorem part_llrrrlllrlrlllrllrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b9c3738379c1b0e7339c360d9b1d9a1b36399cc0e71b361b366c1b36372e706b0d9b1d340f372398db1b9c1b637380f271cc6e8da6e40772791b1ccd9b06cd8e6cd01f22d9b1ad5a361b3635a6c0dcc7718f336066b53672b34366c6cd600
  decide +kernel

theorem part_llrrrlllrlrlllrllrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b363ce1ae876399837386c79c38ec6c0e72c73a6472e636673360e99b079c3363731b360366c78d63686cd8d9b06cd3a66b361cb66c1b34366c6e70dce0d603d16ccd9ce1b86365d2c356c6cd2e706e9683e1cb1acd5686e70d5cd8359ad2e7006b9e13cd89d99c0ce66c6c5d386cd8d8b51b362e70d9b161acb99b13a5cce708db1974c9d63ac2e7106ae70d5ce0d95a636ca6ab66c46ce65a80778e36d876c03f1c0d69b1b94d872db1b613635ad2c6d03c71b3cc37076c3d0d9b1d8738e81db1b361cd83b370ec367603b6366c36c6cd81ece1d9b075b0ecd801cb99b383ce339b1b81d998ecec367801b39c563ad899d3a2d4d4366aa766c4cec75859aa00
  decide +kernel

theorem part_llrrrlllrlrlllrllrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llrrrlllrlrlllrllrlrl part_llrrrlllrlrlllrllrlrr

theorem part_llrrrlllrlrlllrllrl : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_llrrrlllrlrlllrllrll part_llrrrlllrlrlllrllrlr

theorem part_llrrrlllrlrlllrllrr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b79c3ce07ce1e6036e70f6380d6cd86b66c1b8d8f386c76358371b1e70f0ec6c06e70dce0d9b1b3986cd8d9b300fa74387d387606f31c3e60dc6c798f0ec706d8eb61cf00dce1e706cd8f1b1b4366c78e370035ac5b3626c72d31b34d99b0b66c4da58d6c5a6c0
  decide +kernel

theorem part_llrrrlllrlrlllrllr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_llrrrlllrlrlllrllrl part_llrrrlllrlrlllrllrr

theorem part_llrrrlllrlrlllrll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrrlllrlrlllrlll part_llrrrlllrlrlllrllr

theorem part_llrrrlllrlrlllrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6de70f306f387603bb1d0f6380d69ad0e5b668ec1cb6b1d06cd8d9b0e71b360d9b1e4f226cd8d90ece1d8ec21ba70dcc366cd86b66c1b36364d69b3606cd9b0d6cd0d69a9acd013e9c3d381d86cd86e9c372366cd86b66c1b64da1b94366d68ec3666b0ec746cd808
  decide +kernel

theorem part_llrrrlllrlrlllrl : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrrlllrlrlllrll part_llrrrlllrlrlllrlr

theorem part_llrrrlllrlrlllrrlll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x799ce1ce3670366e70d86cdce1b9c06cd8d6366c6cd80ecd8e67306cd9b0db9c360d666ccd603b1dc1b36366c366c6cd81b9c363c6d8736c0dce1b9c1d8e71cda0f1adc0359ad4da0738d9b19b36366c0d9b1b8d86e70d8db86f01d4e039c6cd874e366c1b3636ce1b6706cd0d9b1b9d8373836681d9cc6ce60db9c361f27906b358d5ac07a743b0d9b1b361b36366c0dacd986b59b3079b43b1d86b8d9d03b61d3a366ce01b5b361b66c0dacdb3603b636c1e38d9cc738d9b01d9b0ec761b3a399d006cd8d6a8d9b1b365a680ec746cd8d9b0d9b1b3606d9b0d8ec6e39b078d9b80db3b06d9c1dc39c6cd703b1ce39b00d99b4d680359ad0
  decide +kernel

theorem part_llrrrlllrlrlllrrllr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7a70f4e0e71ce368e71b41cce719ce303ce1e61cce71b361ce366c0d9ce339c700d99b1b9363660
  decide +kernel

theorem part_llrrrlllrlrlllrrll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrrrlllrlrlllrrlll part_llrrrlllrlrlllrrllr

theorem part_llrrrlllrlrlllrrlrll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1acd358d66a6b30
  decide +kernel

theorem part_llrrrlllrlrlllrrlrlrlll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f63b07b1d80f98f63a037389b646cb361ba744db239c5cb1b2c0ec761b363a366c76078f0d9b1c6cd8e81e6738738d9b0396cd8ecc366c766c03cda3a6b6079c3c3671d86cd8ecc01cce71b361b60e71ce3a367603ce3670e6d81d9b1b8dc1b36366e01e9b61d35b03c5b363b360d9b1d9b001e93365a68d9b2cd0d6b16c6ccd68b1b1d724f48e9b585b26cb00
  decide +kernel

theorem part_llrrrlllrlrlllrrlrlrllr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f8cec780f90d9b86b635cc31ba6d11b636c335ac5ce839c5b606ce70d731ba1e0d9b636c30db1b866cce62ea6c1ce2da5ce00f19e3c1b38f0d9e1b3d01e6c63b370e6c0eb6366c36c6cd81d9b1d9b06cdc3b0072d9b863cd8c76761cd806cce66c2e9b50d99ce3616e88d696e1ad92e43a5d49e91ad9a366cd0b71375168399b1d8e16b535a1b38e6366c7382d5b2c9ab5641b398b9c3666cd85ce886b4b666ce3613a5ae988e6cd86d85d4e89b5a36b42dd100
  decide +kernel

theorem part_llrrrlllrlrlllrrlrlrll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llrrrlllrlrlllrrlrlrlll part_llrrrlllrlrlllrrlrlrllr

theorem part_llrrrlllrlrlllrrlrlrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8e6cd9b06d60db386d9c1cd6cd836e700ecd61d9c3b0f21d9b0ec76187638d9b1d86d8db03c786cd8e8e71d80f4e8769d41d8ee01d9c3b198f3874cc35b63c1e38d9d1b381ec7583d3a83cc7900d9b1b6361b3636c6c1bb1c37383668e71ce38d9c1ce366cc1b360f38729b51ccd99b0e5b3360d9b00
  decide +kernel

theorem part_llrrrlllrlrlllrrlrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrrrlllrlrlllrrlrlrll part_llrrrlllrlrlllrrlrlrlr

theorem part_llrrrlllrlrlllrrlrlrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1f63b06e9d80f9c3d8ec03666cd6c31b711cda2d36586ccd731b398636d36c236c6b616b64b91ce2d603a74738ce71c1ce39c6738c1d9b1b39835ccec366c6e3603b39c1e38d9d1ce3b007336c747360e786cd8e366c740f39c39c1d9b1b3706cdb01e6d1b4d6c0e5b38f30d9b1d9c0074b3363672b43573345b1ad98b91d2e3a587a4cdd45a7280f70ec1f3879c06d93723966b0dce89b646e2d39606cd99b30de0f36874ec359b381dc39d1b3580e71b33661ce3666cc1da6cd83c71b3a399d80ecd8763b0d9c6ce8035a6c6ce56366a80
  decide +kernel

theorem part_llrrrlllrlrlllrrlrlrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8e6cc6d98366c7366cd836b037636c1b9b6073c361ce8d99ce30e71b39983c71b06d9b0d6cd879c1e740e6e70f3830ec761b3638d9b1d078f0d9b1c6cd8e0770ee0e78036ce366c3671b360763b0d9b3661b0e9d1b3666cc366cd980d9b1b346cd8d9b00
  decide +kernel

theorem part_llrrrlllrlrlllrrlrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrrrlllrlrlllrrlrlrrl part_llrrrlllrlrlllrrlrlrrr

theorem part_llrrrlllrlrlllrrlrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrrrlllrlrlllrrlrlrl part_llrrrlllrlrlllrrlrlrr

theorem part_llrrrlllrlrlllrrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrrrlllrlrlllrrlrll part_llrrrlllrlrlllrrlrlr

theorem part_llrrrlllrlrlllrrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1bd8e1e9c0de70f303ce1e706cd8e67330d9b1cd636c079c3cc366c6cd86cd8d9b00f98ec1ec76079c3cc366c6d8db06cd8db66c1b603b1d86cd8d6c366c6d3600da5b49b1b31acd68b66c4e5c8e5a6c0
  decide +kernel

theorem part_llrrrlllrlrlllrrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrrrlllrlrlllrrlrl part_llrrrlllrlrlllrrlrr

theorem part_llrrrlllrlrlllrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrrrlllrlrlllrrll part_llrrrlllrlrlllrrlr

theorem part_llrrrlllrlrlllrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b6e70f381bcc76036f31d83763b00d9a6b360f31d86ce366c366cd81d8ec3669b366c06e71b31b38d9c0d9ad99b0d86dce1b9c06b358d66b03b34d9b06cd9b0db9c360d9b01ccd6cd86d9b0396b66c36b40d9b1b361b38d9b06cd8dce1b9c1a366c798f23075a6b43b9c361d8681b360fa70f381f387981acd6874e35b361b6683a71acd83acd686d9c3b0d8768f387610dd8e86e9d06cd9b0d9b360db26d90dd8e208
  decide +kernel

theorem part_llrrrlllrlrlllrr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrrrlllrlrlllrrl part_llrrrlllrlrlllrrr

theorem part_llrrrlllrlrlllr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_llrrrlllrlrlllrl part_llrrrlllrlrlllrr

theorem part_llrrrlllrlrlll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l.l (by decide +kernel) part_llrrrlllrlrllll part_llrrrlllrlrlllr

theorem part_llrrrlllrlrllr : start.l.l.r.r.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad98d6cc366c6d3686cd8da6d036c6d86cd8d4d9b1b4d80ed1adad9c37381b9e6035b7386e703798f300d6a1be9d0f381f4e879c060d6cc6cd986cd8db26d0d9b1b64da06d8d6c366c6d3686cd369b406cd8d4d9b1b4da0dd8ec1e9d05b66cd86cd9b036b66c35b3809bcc798374ec0b66cd9b0d9b3606d9b361b366c0439b763b06e740eec760f4e80e80d68
  decide +kernel

theorem part_llrrrlllrlrll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.l (by decide +kernel) part_llrrrlllrlrlll part_llrrrlllrlrllr

theorem part_llrrrlllrlrlrll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrlrlrlrllll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74ec3b38766c0ece1c7a3e603a7987670e0e71e8e1e9d1e63cc0738ec0d6cd8e79c1b0d9b1d3a36074e9e42d9b1e63a361b36366c03cce6e70366e6360e6d1b60766c6cd86d36366c0759ab9c1ba3c2e6696c1b5373362366b41cdcc359ab9c0db1b1ad8d580d6ad94e6696cd88d9cac356ca73362e66c46ce65a8366d946cd86cd56cc8d9b0036764e19b3b1c367381ccec33a67661b3b01d9b18ece8db1b0d9b03b338766cc6cd86b9a00d5a6ac6ad3560
  decide +kernel

theorem part_llrrrlllrlrlrlrlllr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ccdcce706ec76074dd03b1d86e70dce0dd86c373879c1bb0dc0366eb074dc1e673839e0ecdd03a71d81b36366c366c6e360f3871cd874dc6c1e70f0ec70ee3600e5d399ce1d30ec1b63743a6c3a71d86799b0e3b83a71d80359ccc5ad629b4b46d2d361b334d9b1a8b5a6b44d9b168d9ac5b4a6b40
  decide +kernel

theorem part_llrrrlllrlrlrlrlll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrrrlllrlrlrlrllll part_llrrrlllrlrlrlrlllr

theorem part_llrrrlllrlrlrlrllr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1afa135e3b08cd9b1a6cd8d1732d39689b336668b566ad446cd8b594d6c5a86ccd98b59b1366c69b36345ab536236696a6cd8b5503a71ce19ce3b0f81e66c63b36066ad34acd635959a8d66b1acd40
  decide +kernel

theorem part_llrrrlllrlrlrlrll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrrrlllrlrlrlrlll part_llrrrlllrlrlrlrllr

theorem part_llrrrlllrlrlrlrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1e4e8f31e61b9c36366c3cc791b360763b0d9b1b361ce366c03678cd9b361d83b1c6cd9b0d6cd8035a6b436cd879c1b34d9b0d9b3606d9b0ec359b361ad9b01b36366e50d9b1b360f25ad98d1b363a0e96b358d5ac1b396ce1b0ee5ce03981d8e35b361b683b1d1b668eb0366c6cd86d8d86cd8e366c61b36366c366c6cd835e49b363404
  decide +kernel

theorem part_llrrrlllrlrlrlrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b66c3b60b66c6cd86cd8d9b04db361dce1c16cd366c366cd8237386c74e1b63a74366c1b9c36366c373879c1b360d9b1b361b36366c068ec65b363b09d98f0b66cd86b66c11b99ce0db0db0d9b19b36366c0c366c6cd86cd86cd8d9b0d9b06cd8d9b0d9a6cd8366c69b36366c05b39c3399d86ce0d9b1ce3986cd8e66c1d3ad0d9b1d6031ad8cb66c6e135a6cd86d85b34d9b0d9b608d9b1b361b333666cc10
  decide +kernel

theorem part_llrrrlllrlrlrlrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrrrlllrlrlrlrlrl part_llrrrlllrlrlrlrlrr

theorem part_llrrrlllrlrlrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrrrlllrlrlrlrll part_llrrrlllrlrlrlrlr

theorem part_llrrrlllrlrlrlrrllll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ad358d58d6b15a6b1ad350
  decide +kernel

theorem part_llrrrlllrlrlrlrrlllrll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7d87ac1cccd95acd606d9c36357387332d41e8f43d87b039b91b670d80ed9b30d8e7196cd86ce39c2d4366b2d9b11b360db326c6d9a66cc361b6399b00f916ce6370cd9b1e1b3618dc6e16b3668b60d99a5b8738d8e70b646d2cd99b345b20e59cd8cc6e38cd9a7316e06ab9c3995a8d696c7336398b64078b9d863b3631d9cc0cd99cc5b3636366e1b09ae62e99e63a11b66c36c2e9c4e9d616c86ae4b99cc4d696ba62369d16c9cda8b906ab66c724e67317638e708ec5729b5a38ba64355b36273398bc678c46ad4db1c5b200
  decide +kernel

theorem part_llrrrlllrlrlrlrrlllrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x79c3b3b0d9c0ec6b5d1b3a03ce38d9c707b66c3b01d9b835ec7600e9d9e0763ae8d81e6730f90ee36c61ed98e00f99b361b607acd9b0ec07b5a3ad035ecd1d601d9b1b34d9b0d9b06cd8d9b19b3074d69ad9b0356c6ccd359807746c3e90fb34741f58e80eb6c4eb30d66b4d9b0db07566c00f45b6c3637706e0de706c76374e837601bb19d8f036c673636c1e6c783b636760e9b300e9e2d9e183d3a1e706c6ea74355b54da83b1d41e98e8d8db3b3079c1e70f3800
  decide +kernel

theorem part_llrrrlllrlrlrlrrlllrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrrrlllrlrlrlrrlllrll part_llrrrlllrlrlrlrrlllrlr

theorem part_llrrrlllrlrlrlrrlllrrll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x75b0ee1b3c3699b63039b9b1e035cc6ce616ce3a366c7609b370b99c738e846ce3a3671d82d6c96395a86ce70d9ce0cd9b1e61b36371b06371b85ce3b0e71d823671e61b363d05ccd3671b0b91d8f0db1e0b56cc580f3879b61b81d9b835b398e66ce01d9b61b360ecdc3b0d983b36366c366c6cd81ecc766c1d6c3b36006d8f0e78673b0d9e03cd8cd9b1b36076663b8ec36601d2d6c93d23659a3d2672b43573345ccd371b1b09ae4b5d311b535b342d936586b64b5d313a5ad239b51727280
  decide +kernel

theorem part_llrrrlllrlrlrlrrlllrrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7a2ec6cd873871b36366e0d9b0c736c39b60cd9b1e61b363b38186cd8f0d98ce667316c8d731726b662e41e2ee0d9b19da839b61b866cd8dc6e0d9b830e6c66732b51b363c3670ce71b1b385b203a7711e6c4ecce066ce363670b64e71a6ce16c8e66b631726ae668b43a5ad89d2d691b2d365836715b361b38cb51b370da371b0b64d9b1b1b3616c86ad64d725b36236732d00
  decide +kernel

theorem part_llrrrlllrlrlrlrrlllrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrrrlllrlrlrlrrlllrrll part_llrrrlllrlrlrlrrlllrrlr

theorem part_llrrrlllrlrlrlrrlllrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7cc339ce366c1b66c1b36397536b035dc0735b37036ce7035cd86b5b31ad981ce3d3a00d6d8ce6c6d81dc6e0f3631da6c6cd8074d73c21ad62d6cc6b660d6cc5ad4d66cd03ce1d2dc0ea5b4d6874b9b0770f20d65ad9b0d9b3607334b669b361acd9b01d2e9b60d6c5ad4db3406b4b6669b330d696cd3366983a5b4da1d4b69ab5003d8ec1ec1b4d8dc6c37361b1bb0d81ad9b361b366c0d6b66c366cd80ed35b06b66c7336701e6c399ad8d9cc036d8f06d6cd86d9b01b63c3679c1b3b03b8dc1ad9cc738d9b003b1d86e1e38d86dc35a5ce839d0e973874b64763a00
  decide +kernel

theorem part_llrrrlllrlrlrlrrlllrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrrrlllrlrlrlrrlllrrl part_llrrrlllrlrlrlrrlllrrr

theorem part_llrrrlllrlrlrlrrlllr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llrrrlllrlrlrlrrlllrl part_llrrrlllrlrlrlrrlllrr

theorem part_llrrrlllrlrlrlrrlll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.l (by decide +kernel) part_llrrrlllrlrlrlrrllll part_llrrrlllrlrlrlrrlllr

theorem part_llrrrlllrlrlrlrrllr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d3a3ce1e706f0d879c3cc3786c0e71e70e366c3b1d86cd80d9b1bb0d879c38dd86c1e70d6cd83b1ccc3ccf1e073ce0dc0f38771ba07635c1f13a79c1bb00738d9b0e71b360f1ac6d1f387983ce0d9b078d636c3ec3879d81b3600e5d8ec371b0ec6b63981aec71b361ce366c079c3ce0dd86c3ad86e60f38766c1d8ecd81d9b1e61cee01ccecd8766c0ece1e8766c3e600e71b361d8ec366c1e3636c3ccf1c1b8d83c766c1b61e63761b00356b16cd89ad1cb4c6ccd998b59ab44da968d6c5a9b40
  decide +kernel

theorem part_llrrrlllrlrlrlrrll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrrrlllrlrlrlrrlll part_llrrrlllrlrlrlrrllr

theorem part_llrrrlllrlrlrlrrlrll : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccda668e2d5ac53a568e95a6a35a99b1b35a3661d3a16ad35a29acd68ad1ab668cb5a94d5a0
  decide +kernel

theorem part_llrrrlllrlrlrlrrlrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7719b8dc0ecce1e71b80eccdc6c1cf6c603c9e661d98e0e71d867a75b1d80fb13ad8ec03b34d99b0d9b1b33580e7a1dd00f38d8cf1b661b98d87336076663b36366c36c73600
  decide +kernel

theorem part_llrrrlllrlrlrlrrlrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e719cd8e703b331f1d86c0ecce746c1dd6c603e276661d9383b35b363b06b4d99b3601d9ad36670d69b3580738ec0f9d0e5d38e7036e1b638d9b035b361ad99b361b3606e70d5b35b300ed8e1e66c1e70d733a701d9b0db630d66d6cd1b66801ad56ccd9b0d9a6cd81aad9a66cd8c1ad2db346b66835725ab4d9981ad9a66cd8c35b360d696b359874b641b66c6d836cd8d6c0d5acd9b0d69b3606b2d9a66cd366c036cce1b66cc1ab5a66cd30d65b36003cf439f0399b9360e71b0766cd86cd86cc1f5686bd07363c33666cc61acd8d659cb92c1ec3d83d86bc0e6c6d9b0d80ecd8d99b316a6ccd98b4366d2d691b3560d9b1b3561b36a366c00
  decide +kernel

theorem part_llrrrlllrlrlrlrrlrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrrrlllrlrlrlrrlrlrl part_llrrrlllrlrlrlrrlrlrr

theorem part_llrrrlllrlrlrlrrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrrrlllrlrlrlrrlrll part_llrrrlllrlrlrlrrlrlr

theorem part_llrrrlllrlrlrlrrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7a38f587a0db3874ee3366e01d3d06ce66c6cd836771b0dcd80d6ce366c1b3b3879b0039d3b3606799cc3b3366c0ed83a7647606cd8ec766c1ceb6039b1d3b3839d9b00f38ce7187d8e0766c35d81dd86f380799b0f43b3987d303b379c00399b9c3799ce03a6e81b37983e83b361d99d0766e81d3b23b00d99a6cd8d45b2d4d96a26b3662d9ac46cd62da53a5a1b36364d9b1b4d82e65b2738b99136666ccd16ad365a88d5a6cb45acd9a29ad8b940
  decide +kernel

theorem part_llrrrlllrlrlrlrrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrrrlllrlrlrlrrlrl part_llrrrlllrlrlrlrrlrr

theorem part_llrrrlllrlrlrlrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrrrlllrlrlrlrrll part_llrrrlllrlrlrlrrlr

theorem part_llrrrlllrlrlrlrrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7a743ce0ec746ce366c3ce1c6cd81d38e71b361ce366c03c9d1d3a3ce1e61b361e63a366c0e71ce366c3a71b3600d99b1b3360e9d1b361b366c1b363729b94366c6cd81b366c366cd8366c6c9b36366c079c3b0d9b1b361b36366c0dd9c3b06f387606cd9b0d9b360e79c1b363ce03ce1d8cd731b9806e93d30dce1e1b363b0d9c1b6c3b60dd86cd8e01b36366c366c6cd80ec761b36366366c6cd81bb1c373839ce369d81b5ce80d9e63b0dc6cc3740d666b301b66c3b9c360d9b1b361b36366c0db361e706cd8d9b0d69b360366c73cc718e763b086cd8e6a73a641bb1c373a0d4f19b38d876c3b4371ce306cd0da9b9472e670d681d8e3669b361b34d9a0d9d8ec366cc361ae5b3872d9c06b535a01b360
  decide +kernel
