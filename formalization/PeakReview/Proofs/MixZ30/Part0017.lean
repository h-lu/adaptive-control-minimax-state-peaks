module

public import PeakReview.Proofs.MixZ30.Part0016

/-! Mixed root zero, proposed leaf ranks 27874380 through 27896592. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrllrllrrrrlrlrrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b58d99ccc35a6b4d68c366b1b35872ce71c8e59cce41b36366c3669b46b4d835a6c6b4e1ccd368d9a6c0d66b1ad8d6c1b363670d9b1b3600f46d9b1874d6c3a6b60e71cc6cd3639c1ce39c3669b1d381b36359ac3666c6cd8d9c00d66cc733c399e06b4d69ad187638d3d368dc1d876383ad1c69db1ad8736c0e8eb4703a71ce1cd8e3a707638e9c366cc71e6380d99a6cd87334da1b334d99b30d99a6ce606e38d366c3719b1b60e6c71b1ace71b07363636366cc06ad8d6c356b46ada0d66b46b361acd9b0d99ad006d9b0db3630d9ac6cd61cb3a71c8e59d8e3906cd368e69b0d99a6cd87334da0d99b1b46cd8da1cd8d8d8d9b30dc71b1b6035b1ad86ad8d6c1acd8d9b0d99ad1acd800
  decide +kernel

theorem part_lrrrrllrllrrrrlrlrrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8f88d6c72ec7035b1b61b398d7380d71ac6b635b06b4d66b0d9b1b3606cd68d9a6b36036c6b9c1b36371b0d9ac73367035b1acd9a0399e31d8f0ece1d981cce63ac761b66c3b3601b366399b383671cb4d8738da7406ad8d6c356b61ab5a0d66b1b33661b3635a366731cce603669acd86b358d99a72d01cf88e72ec7035b1ae61b3c6397380d6c6e1ab635b06b398d99ac366c6cd8d681acd9a359b1acd600
  decide +kernel

theorem part_lrrrrllrllrrrrlrlrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrrllrllrrrrlrlrrrl part_lrrrrllrllrrrrlrlrrrr

theorem part_lrrrrllrllrrrrlrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrllrllrrrrlrlrrl part_lrrrrllrllrrrrlrlrrr

theorem part_lrrrrllrllrrrrlrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrllrllrrrrlrlrl part_lrrrrllrllrrrrlrlrr

theorem part_lrrrrllrllrrrrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrllrllrrrrlrll part_lrrrrllrllrrrrlrlr

theorem part_lrrrrllrllrrrrlrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e4e36b63a70f41e660e768ed0de81b6878ecd6366b0d9b1b3580de8ed0ed1d6c00d73474e6396da27c40da71ad636866b63366b1b0db48e5b3631e4366b1c6cd359b0d9b06b66c46cd8cd66cd1b60dad88399e4e80
  decide +kernel

theorem part_lrrrrllrllrrrrlrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38d9b1ad8da1b6c0db63a63c0d6c6e986b4d9b0d9ac6ce60db1b3581b36366b1b3636c1cd6c039d9b11b359ad1ad39686cd8d9ad01bb48ecd6366b0d6c6cd806db30e6b39688e9ad874d6c1cce63671cc366726ce39c0d69b361b34d99b00dd9b11ce35a733472d399c86cd68d66cd00371c7b0ba35c1ccdad8635e30e66b63875b06d8d9ac386e98e39b36180d6b1ad61b2da668e5cb06e61b35a368d9b1acd86cd836c8d9b1c6b4d9a35b06dc4399a6cce61b361ae358d6c6b60d69ad06b646b4e668d6c359b1ae3586cd60d73883c9d1b5b13b480
  decide +kernel

theorem part_lrrrrllrllrrrrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrrllrllrrrrlrrl part_lrrrrllrllrrrrlrrr

theorem part_lrrrrllrllrrrrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrllrllrrrrlrl part_lrrrrllrllrrrrlrr

theorem part_lrrrrllrllrrrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrrllrllrrrrll part_lrrrrllrllrrrrlr

theorem part_lrrrrllrllrrrrrlllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4da8e9b50d69d1ab6635a835a6b474da3a740d8dac6d61b58dac1ad35a3666cc6ccd981ad35a369b61b4da06cc3a7474e86b5a9d06b4d68e9d1d3a066d4db30da9b660d69d1b3366356cc0d69ad474da3a740d836716e370d1cad9c473366c33a5b36306cd8b66c6cd86ce0d9b173636c3670366c6d368731ad35a35b1b61b01e5336ce1794367173636c391cadc51ccda6c363a66cd8c06d8e0
  decide +kernel

theorem part_lrrrrllrllrrrrrllllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6b66d1cd86ce0d7363c390d69ad1b36366c3986ce2e6c6d873036b6366c35a6cd8369b06d9ad1b35a1b4d81ab64e5a359b31acd986cd83666c5b35a366b4366c03e299d2d9b1d84f8a1b69b361d35b06ce0dda2e435a6c6b3670d9ac36706ad9b47361c80e6d31c366b6871d97264d671c99ca9ad8db0db1b83730db1e1c983e972641c8
  decide +kernel

theorem part_lrrrrllrllrrrrrllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrlllll part_lrrrrllrllrrrrrllllr

theorem part_lrrrrllrllrrrrrlllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6f298f8a674b6c6c4f28396e42d6d6a5d213746c7a46b4e8d9c174e8e9d0d6b4d6835a6b474e8e740c6d4b7471e46b4e8dc7046b58f299b670bca0db508
  decide +kernel

theorem part_lrrrrllrllrrrrrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrllll part_lrrrrllrllrrrrrlllr

theorem part_lrrrrllrllrrrrrllrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d8db0db1b60d69ad1b36359b035a6b46cd8da6d0366366c6d8db06b4d68d9b1b3606b4d68d9b1b3606d8e0da6d86d36c1ad35a359ac6ad606b4d68da6d1b4da0731b636c36c6d835a6b46b363666b035a6b46d368da6d03660d9b16cd8d9b0d9c1b362db1b61b3606cd8d9b0e70d69ad1b363981b363366cd86cd835a6b466ccd9b0d9b0366c6cd86cd86b4d68d9b1b3601b362d9b1cd8730d9b16e36398366c6cd86c6b4da366c60d9b16cd8d9b0d9b06d368b66c6cd86cd81b36366d0d9b0d69ad1ad35b0e7006cda63674c0
  decide +kernel

theorem part_lrrrrllrllrrrrrllrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ae4d9b1b8d88e731b4dc36698369ccd91b3666a0d9b1b361b361ad86e38e6346b635b0d9b83730db1b61b361b41acd9c359ac366c3671b360d9b1b361b361ce360d9b1b361b361ccd9b06cd8d9b0d9b0d9b3807363c393395369b1b361d1b38e4c366c6cd86e3707339c1cd8d8d9c3586cd8d9b0d9b1cd835b38366c6cd86cd86e600d9ad3a1b560
  decide +kernel

theorem part_lrrrrllrllrrrrrllrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccd8cd9b1b361b4d8399b19b36366c36c6c0d69ad1b36366c366c1ad368cd9b1b361b360359cc6cd8d69b0d6c6b606cd366c6b35a686cd8d9b01ad35a8d9b361b360d69ad1a6cd366c366c03665b35a366b4366c1ab66c6cd86cd81ad35a366c6cd86ce0da6c5b36366c366c06b366c6cd86cd8d9b06b636c0d9ad366c369ad835b1b60356a6ad46cd8d9ac366c1ad35b0cd9b1b3586cd80369c6cd9361b4cda9c0
  decide +kernel

theorem part_lrrrrllrllrrrrrllrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrllrrrrrllrlrl part_lrrrrllrllrrrrrllrlrr

theorem part_lrrrrllrllrrrrrllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrllrllrrrrrllrll part_lrrrrllrllrrrrrllrlr

theorem part_lrrrrllrllrrrrrllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b362dc6e1cc36716ce3435a6b46d8db0c6ce2d9b1a0da6d85b36366c366c1b6362e6c6e1b3606b4d68d9b1b361ce0d9b16cd8e6c39c0395ca674b66c63ca1b38b9b1b61b383656e38e435a6b46cd8db0d86ce2dc6e1a039b1e0d9ad399b3886d879c7264dc71c999b36366c38d9c7260f671c99072369b474da1d38d69ad06b4d68e9d1d3a06c6d368da6d0d69ad1ad8d6a0d69ad1d368e9b40e61d3a3a7436b4d6835a6b473a3740d369b474da1ad3a35a9ad06b4d68e9b474e81b0732d9b18d5cc8d6cd866b66c4366c5b8dc361b362d9b1b06ce366c34da746cd8c0f299b9c2f28738b66c6395ce235b3619ad9b180db1c0
  decide +kernel

theorem part_lrrrrllrllrrrrrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrllrllrrrrrllrl part_lrrrrllrllrrrrrllrr

theorem part_lrrrrllrllrrrrrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrllrllrrrrrlll part_lrrrrllrllrrrrrllr

theorem part_lrrrrllrllrrrrrlrllllllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e38e6399b0e6c7390d66b35a1b587363c0d69c678a371b86cd878f0d9b06e363c6730f1e1b3701b3635b1ac1b36366c366c6cda06ccd9b0e71b360d733473371b039b1ce0d9b1b61b63c0356d1b35a366b4366b46cda0da6b46cd681ab8d6a6cd6875369c1cd8f01ce39c39d0f1b1e361d3b0359b360e66d31b35a61ad3635b1b36039c73874ec1e370e6e0ec7606cd9b06b4cd69c366b4e0d9b1b3600
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlllllllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ce339c73836c8d69b46b4da1ab35a6b41b36366c0e719cce61b1b4d5a8e6d4367039c6c738d8738d6c39c7381b361b36366c366c6cd81ce39c366c39c6cd8738e70366c36731b358734e6c035acd68d9b0d9ad1b35a0d99b3606b66b46cd86b5a366b41b39b01b2e6731b0e8d9cc733986ccd9b039c5ce39c361d1b4cd98d699ad30d9b3600
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlllllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrllllllll part_lrrrrllrllrrrrrlrlllllllr

theorem part_lrrrrllrllrrrrrlrllllllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x75a399b1b383b34738e6371b03ad35c1e66c6cd80ec6b1d63968766c3b38d80
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrlllllll part_lrrrrllrllrrrrrlrllllllr

theorem part_lrrrrllrllrrrrrlrlllllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x79c5dd930eec9839c0
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrllllll part_lrrrrllrllrrrrrlrlllllr

theorem part_lrrrrllrllrrrrrlrllllrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cf0d8e71b0d9b1ce1ce3a7439c7303699b31b3661ab535a3671ac356a6b46b3535a03c786c73c361acd8d74c733606b4cda6d0d9b30da9ad86cd56a80d6c6b46e35a1ad8d68e71ad06b3639d1ce1ccd81ad35b0da66cc6b4cd69c06cdc35a39c6b4366e1cb91e3c35b0366c74ce6366c0d9b1b361acd9b0d5b1ad3680356d91b33670d9c6b439c6c6cd86b358d68d9b1ad806ab6a366d1b361b35a366c1ccd8d9b0d59acd46cce7006e3639c399cd1ce0d99b3360d9b1b361b336635a71b36039c6e1ce1cd39b0e741b3366c1b36366c366c6cd86b36366c00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllllrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce339c6c35b2399cc733661b34d8d9b1b36039c6738e706d91ad335a635a66b4e0d9b1ad366c0366c6cc6cd8d9b06cd986b4d68d9b1b336606e36366c39c6b4738d8366cc366c6cd86cd8d66cc035b33663666cc366c6cd8d81ad9c6ce1b368d9b41b36366c072d6c6368d69ad86b4d9b0365b3638746cd8d9b0d99b3600
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllllrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrllllrlll part_lrrrrllrllrrrrrlrllllrllr

theorem part_lrrrrllrllrrrrrlrllllrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd66ccc3760db346e0
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrllrllrrrrrlrllllrll part_lrrrrllrllrrrrrlrllllrlr

theorem part_lrrrrllrllrrrrrlrllllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e717764c3bb89839c0
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrllrllrrrrrlrllllrl part_lrrrrllrllrrrrrlrllllrr

theorem part_lrrrrllrllrrrrrlrllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrlllll part_lrrrrllrllrrrrrlrllllr

theorem part_lrrrrllrllrrrrrlrlllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1fad398d69b380f9a740db3639c39c6c366c6b1b36399cc06d9b1ce1ce361b36366b403d7321b666cc6ccd9a6c07b50db38d98d99b3600f5cc741d732366c6cd86b53a8e6c6d0ea5ad63a01ceb1b3636c35cc7406f38d8e67306cd39c7386ce363b1e00de669d0d99a738e70d99ce000f96d99ce1ad87363c0dd287b0db34d98d99b3603c6d66c6ce806e74a393793669ae63a06ea00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrllll part_lrrrrllrllrrrrrlrlllr

theorem part_lrrrrllrllrrrrrlrllrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1eb49d46e71ce1ce1cce9d0e71ce06b60dae6363a6e383073b9c4c39db2606d4cdada68e71b83a9b63a0f11bc943c71bb1d8731d8f0e706b98378cd8d730d00e9749d8ec3c760bb3636847670ec71d8e1cc3b8e1d9b1b3836701b371c5a3733626ece107535b343d434f14b5a6b46b3535a1ab963969cb41cd39b06ce3670735a8f50d394399ce1ce39c1b638ec706cf06cd58e6c371c1d3663a33c51b3635a39c6b0d9b1ad1b3635a8366cd835b1ad86cd8e6c0d66b1cce61ab56a3669acd41b361ad8db0d9c03d3572d0f50f13272e63a34f14b969cb91b36397306ae5a399a78b906d3639b41b4e36c7075356b343d43c4e500
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllrlrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ae97239c762ec43a9ae5c83aa6ba61ea839788e9ae5a178939726d1cb93686b4d639726b41acd4d98e71ce0d56b351acd4d66b01b2d9b1b6072d35a397272e439cb35a0da6b61ea8397883c69e39873a1b4d8f1e074ce9d0e99b0d5ad351d3a3726d01b3636c36a6ad687356a07398db0e9d836678e0e9ad875a0e6c71cd8872e4d68d69ad0e5d89ae472f18d720e71ce1b361ad35a359ac35a747380da6c733698d9ad303c5cc72e46cd8d721d8b939723c678c72e41b363668d56b31d339d01b4d8d9ac73600
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllrlrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3639723c786b60e66c78b91e3c39730366c6ba6366c0d6c6d86cd8e6d03666cd878e366c1ae5a399ccd81cd8e741b638dc7035a71ad3872e4e35c9b41b36399b1b3606cd8d9b1b3606b4d68d69ad0e5c9ad1cb935a0d9b1ad8d8366c6cd8e6c039c6b61cce61e363c6c369d06cd35a6c1b36366c35a6cd86ad366c0738d9c39c7383c6e1cdc1d8ec0d99b360d9b4c6cd86cd8d9b01ad36366c35a6d1ad3683666cd8369ad1b398d9cc0d69ad1b8d86b635a366c6b41acd9b06b4d68d9b1b3600
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllrlrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrllrlrlll part_lrrrrllrllrrrrrlrllrlrllr

theorem part_lrrrrllrllrrrrrlrllrlrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4ec68d69ad1b370d9b0c3a6cd8766366c730366b4e36646d9b0db20
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrllrllrrrrrlrllrlrll part_lrrrrllrllrrrrrlrllrlrlr

theorem part_lrrrrllrllrrrrrlrllrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1eb9c4e1d6c9c1b9c738738738e70e71ce06b66c0dce39c39c39c74e8738e7035ad01cedc4c39dce2606e71732732e9cc0dab3437c3e0dc6f039c73c0f5a1ec1bb0dd81f0dc3e1bc0366c74ce9d0e66c06f1c6dc36c1cf0e781ccdd1b83c6f078dc06cd8e9ad803e1f06ec761b1d8ec39c1b2d9a6c0dd8ec39c3b8770738356cc00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrllrrrrrlrllrlrl part_lrrrrllrllrrrrrlrllrlrr

theorem part_lrrrrllrllrrrrrlrllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrllrllrrrrrlrllrll part_lrrrrllrllrrrrrlrllrlr

theorem part_lrrrrllrllrrrrrlrllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e7178e39c0d96c9ce94bc71ce1ccd874d8f41b358f0e6c46b4e33c50dacd8e6d1e06e51ab5acc366d1b35a1b3366c1b4d6c366b540d5ae1ad4d9ad0e6b60e6c78036c74aa72cf4e63e21cd63a3d511d3a500f2b9c721ab64da5cd59e291b70dd3ad035a39bc1d00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrllrllrrrrrlrllrl part_lrrrrllrllrrrrrlrllrr

theorem part_lrrrrllrllrrrrrlrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrlll part_lrrrrllrllrrrrrlrllr

theorem part_lrrrrllrllrrrrrlrlrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7ce23b370d9b07b1d8763b01b398d9b0eb661ad35a07719cc369b360f638ec706e6c73601d9c6cc399b1b3703d8ec3b1c1d99b0d9b1b3603b1ccd8d9b0763c71cc6cdc01b66c6ccd986b60db3635a6b0db03a66b4d9b0db074cd9a6cd86d80db3366c3687666cd86c1b66b46c36b3668d80e99ace3670d69c6b4d8366cc1d335a6cd86d356b06cd81b3366c6c368d9b1b361b360d99acd86d1b3636730d9b01b66c6cc6cd8d9b06cd836cd8d6366c6cd8366c0e96cd8d9b0d9b072e66c6ccd986cd800
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7ce23ac75b1b306cd8da6cd81bccd87681ce66c3b33986cd9b036d9a606d9a6cd86cd836cd8e6730d6c0e99b36366c1b4cd66b46b6036cd9b0da1b59b361b41b66c6d0db363680da66cd8d9cc366cd81b4cd99b31b4cda61b36681b3399b0da35a6b46cd9a0d99b38d86d1ad8d6c366cc06d9b1cce61b360db3398d99b38366c0e5acd68d9b072d9a6cd86cd800
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrlrlll part_lrrrrllrllrrrrrlrlrllr

theorem part_lrrrrllrllrrrrrlrlrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f15d69c3ad3836ccd8d9b1ad835b06d9b1b1b36366c1ad80e769873b4c0eb4d6cc1d69ad41b66c6cd86cd8e706ccd9b036cd8d9b0d9ad1ce0d9b3601e3b8cd9c35b20f1e719b8d86d9003d3d0aeb4c7661b5a6c6cd8d9b06b60db36369b0db01ced30e76981d66c3a8db36366c35b1ce0d9b06d9b31ce61b380f1e719ce361b5078f38ce66c36800
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrllrllrrrrrlrlrll part_lrrrrllrllrrrrrlrlrlr

theorem part_lrrrrllrllrrrrrlrlrrllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b1ac368d9b1b361b360d9b1b361b1cd8db0e70366c6cd8d86d1ad35a366c1b36366c3635b1ad86cd80db266b358d66cc366c1b64cd9b1b361b3606cd8d9b0e35b1ad86cd8366cd871b36366c35b00d9b1cce61ad6399b306ce1b3639b0d9c1cda3d0bc51b36366c35a9ad1acd60d9b0da6d1cd8dc0d69b361b4d6c1b386d8da36701b3634e71ce1ce0d6c359acc6cd586ce7036666b4e706b1b3639b0d9c0d9b1b1ce36371b06b61ad8d9b0d9b3606cd8d9b1b360db0d9b1b361b3600
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrrlllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x799b0d69ad0eccd9873a39c0ec761d8ec1b361b666cc6ccd98366c0e9b36366c1d4ec761d8ec0798ec3b4760d9b0eccd68d69ce06b4d680ecd1b4e1d9a371c1d8f30ec768398eccd98d66b41b381d9b1adc0f4ec39d80ec761d8ec1b361d69b1ce360da6d00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrlrrllll part_lrrrrllrllrrrrrlrlrrlllr

theorem part_lrrrrllrllrrrrrlrlrrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e3c2bb1d8738738ee7131dcc9839c0
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrllrllrrrrrlrlrrlll part_lrrrrllrllrrrrrlrlrrllr

theorem part_lrrrrllrllrrrrrlrlrrlrll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccd8dc6c6cd835b0d6c6cd86cd9b0366c7336366c1b61b36366c366cc0d9a6ccd86d86cd8d9ad06cd8d9c6cc36c366c6cd980d6c99b36366c366c1b9c4cd9b1b3986cd81acd9a38d9b1b360d6c6cd871ad35a366c039c6b4738d86cd8d68e71ad06cd9a1b36366c366c6cd81ce35c39c738366c6cd8738d9b0366b0d9b1b361b3639b01b336635a66d38366cc366c6cd8d9b0366c6cd86b4da35a6c1b361b4da366c6cd806ce63639c6e1ce0d6c366c6cd86cd8d66c0e6731b1ce39c3a741ad86ce63674c3666cd80e66c6ce3661b361b368d9a6cd81b38d98d9b1b360d9b0d69ad1b3366c00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrrlrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4d9b0ecd86cd8365a6cb46cd8d9b0d9b036cd874d69ad06b358d9c6e386cd80d9b3875a367072d35a366c6cd8730766c3ad370359ac6e3398d9b00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrrllrllrrrrrlrlrrlrll part_lrrrrllrllrrrrrlrlrrlrlr

theorem part_lrrrrllrllrrrrrlrlrrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d8eb42bb4768738738eb9c63877389839c0
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrrllrllrrrrrlrlrrlrl part_lrrrrllrllrrrrrlrlrrlrr

theorem part_lrrrrllrllrrrrrlrlrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrrllrllrrrrrlrlrrll part_lrrrrllrllrrrrrlrlrrlr

theorem part_lrrrrllrllrrrrrlrlrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7ce23ccd87671b0763ac1d3b30e741b66b46cd86b58d9b06ce6c0db35a39b0d9c0d738c71b4cda63699ad30d9b3606b9c638d66cd86cd5b06cd80dce370e71b0d6cd81b9c738738d86b606d9c6ce1ad38d9c1b35836cd8d9b0d69ad1b360d9b00f1b339c35b0e6c781ba51d38e70f1e1ce0d96cd0d699ad386cd6986cd8d9b039c738733986b86cd5a8e6c371c06d9b1b346cd8d9b036cd3636780ec99b4e366d0d9b46cda0d9b1ad36074cd66b46cd686b5a366b41b36366c003e647b1c7383d9c0f3361ecc0ecc71d8f40de296b998e366c7361b38365ca1b99b1ac6c3728dad366c369ad8366c1b66c7361cc075b1c5e29372974cd9ad4736a1b383978a00
  decide +kernel

theorem part_lrrrrllrllrrrrrlrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrllrllrrrrrlrlrrl part_lrrrrllrllrrrrrlrlrrr

theorem part_lrrrrllrllrrrrrlrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrllrllrrrrrlrlrl part_lrrrrllrllrrrrrlrlrr

theorem part_lrrrrllrllrrrrrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrllrllrrrrrlrll part_lrrrrllrllrrrrrlrlr

theorem part_lrrrrllrllrrrrrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrrllrllrrrrrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrllrllrrrrrlrl part_lrrrrllrllrrrrrlrr

theorem part_lrrrrllrllrrrrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrrllrllrrrrrll part_lrrrrllrllrrrrrlr

theorem part_lrrrrllrllrrrrrrllll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ad4d5a8d9b1b361b360d6c6b4d6835a6b46cd366c366c1b359ad0356a6ad1b36399cc391b3635a6b41ad35a36731ccd86cc35a6b4d680dac6d86d98dac1ad356a3666cc6cce6606cd8d9ac359ac6b36606ba6386d8db0d6b1ad8356a6ad46b358d99b340d9a6b361acd63666cc0e71ad35a1c1b6635b30db31b660d6a6b4733366636666ccc0d66b1acd61b33663666cc0da635b31ad61ad98d73306ad4d5b236669b3346ccd366681acd6359ac3666cc6ccd981ada74380
  decide +kernel

theorem part_lrrrrllrllrrrrrrlllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b99b46cd878e366c3c71ce06ce6366c0dccd9a366c399cd1ce39c0d9b31b3580d6c6ce1ad38d9b0d69b46b4da06b4d6872d35a366c6d361cce70e69b06b636c036cd8d8d9b1b0e66cc6ccd981b66c6c78f0d86ce366c366c6cd806cd3671cc6b4d8d9b035a6cd835c6b1b4d8d9b0d69b1b360d9b1b3600dce3a743c71ce0e674e878e8e740d9b1cd81b674c7339c1d3b4706cd8f01ccd8d69ad1ad35a1cb935a39726b40d69b435a6b473398d9b1ce0d9d31d38e9d0369b407b1d86c78f0f1e06ccd9c366cc0f63b0e70f1e1e383666cd86b366c0366b635a371b4366c6b46cd8d681b36366c1b36366c738738d874e3a743c7873606cd8d9b003a66ce26c6b4d68d9b135d381acd699b389b40
  decide +kernel

theorem part_lrrrrllrllrrrrrrlllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b71b1a36cd836cd8d8d86d9cc6c0d66cd8d8d9b1b0e71b86c6cd8e603999ccc6cccd9986b6635b30d6ccc6b66680d9c6b4d68760db61e879a3d06d9b1d86cd8e637301ccce58e667330d6b1ada1ad9a39b3406cd8d69ad0ecd80db368d8d86d6b1b06d99ace1a3ad8d06ec71cf06c738dc361d38e70d8e71ce1b01b333998dc667330d6ccc6b66686d9c635b8e301b5a743876c68ed0f347683b36636730e78731ce603999ccc73339986b671a3733439b8e346db1c680d6b4d68740
  decide +kernel

theorem part_lrrrrllrllrrrrrrlllr : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrllrllrrrrrrlllrl part_lrrrrllrllrrrrrrlllrr

theorem part_lrrrrllrllrrrrrrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrllrllrrrrrrllll part_lrrrrllrllrrrrrrlllr
