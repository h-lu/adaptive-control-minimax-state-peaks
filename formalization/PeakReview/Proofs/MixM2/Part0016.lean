module

public import PeakReview.Proofs.MixM2.Part0015

/-! Mixed root 2, leaves 281359 through 299311 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrlrrlr : start.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6e3364d6d19ab52369b5435a6c4e71b1a9cd8e6c38d5a46cce71c365ab521b4d68e359b361c35b235ac6d40d5ab4d60d9cd19ccce6689ae6336669b363611ab53556b321ab4d5a89cd8e6c38d9a6cc4e71ce19b363662369cd871cd39b0c6b4d35a68b5a69ad3610d9b3866b49ad2d691ab35355aa07436669b3568e3931ae4d6a36935696cccd49ab5a46d22366b31b1b29ab2d54d8d469ab4d68d5355a69a24
  decide +kernel

theorem part_lllllrlrrl : start.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lllllrlrrll part_lllllrlrrlr

theorem part_lllllrlrrrlll : start.l.l.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7ce360df1c6c0e4f1e1b87a8e3b03ba8dad078768c763c36c6e36399b06d8d9b361b8d80e6d365a73340db46cdc9c366d8c6c1d5a836719cc73391b363c39e0ec71ce06cd8d98d9b1a3666cd86cd86cd8d6c06cd98d99aa6ce3641ad358e6c71b31b3350d6b341ccd8d9a366ac68e366a980
  decide +kernel

theorem part_lllllrlrrrllrlll : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cce4d69b1b4d839726b46b4d61b3358c3666cd86b34d69b41b34d35b1b0d5b2683a761ad3a1acd4d9ad0d91ad36983966d3391ad363668d646ce3670d69b46b4d835a6c6d31cb921d3398d9ad1ad86a366b46d4ec340
  decide +kernel

theorem part_lllllrlrrrllrllr : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce399cc39c6c369cd86cd366c1cce6c35cc0dccce9989b9c73869d98f360e70d873a6681b59372cd4da06b969a4d74ec36364d968e99a6b40da6d681cdb236d0ea9d51cc0e71cce61ccd87370e6e0da6d1b4da0e6c7361cce607399cc6770ec3b1d831cec761ce1a0db3633c7878e18e738e70c0db2cd4d9a873656a6cd940d9da3b0d8d3658ec7686c69ce3341b3c786c66cb1da3b0d8ce719a06d6b0dad6039c7366b46c36cd63681ce39ab1cd6681dc66c9b30f38d8d98e66c0ecb3534759a9ad03a75a1d3a00
  decide +kernel

theorem part_lllllrlrrrllrll : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrlrrrllrlll part_lllllrlrrrllrllr

theorem part_lllllrlrrrllrlrlll : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7d870f3c0f6730f07ad87680ecd8d9b8366c39c673b43b41da33b367076074e8e9d80e9d1b39c0799b8e1b473c3b4371d83b61da1e3b40e99d30763b0f31d835b1d38e9d0079d86e1b361d4eb4d839d0e9d86e0733673037638e70d68eb4d8766c1d8ec1d33983a761ce1b363a746c00dcc71dad1c3ce0d9b63346da6d00
  decide +kernel

theorem part_lllllrlrrrllrlrllr : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f660f5b20e7c83cb9c3b1d8763b038ec761d8ec1c1f8e1e38ec7831ce3b1c380f8bd0de19b88dc6789bb0cdc4371d873c1d9b0f3606d878f0f2d9b1839c75b20eb4d68d9738d8c1e66b5a40f1c763807c5e2e472d3c5c86e3c3b8760e367686f0766b43b681ad806cd9d866f09db0cee11ae8cdd1399c876c6d0ecd83b4d8766c0d9b0eb4d356b07666ad41d68eb41d8e39c036e2f13c5e23c5c9cb90ed877076c3b81b1d9ad0eda0eb476836680770e35b4da1b700
  decide +kernel

theorem part_lllllrlrrrllrlrll : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lllllrlrrrllrlrlll part_lllllrlrrrllrlrllr

theorem part_lllllrlrrrllrlrlr : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6f63c0ecc7336c7273680
  decide +kernel

theorem part_lllllrlrrrllrlrl : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lllllrlrrrllrlrll part_lllllrlrrrllrlrlr

theorem part_lllllrlrrrllrlrr : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e38e5b8e68e6d03b3b06cd8d9b61b336603b9a89e738e65b21e6cc075a3b2d90cf23acd9b0771b1b361b8da371b40766da076d1c06d966cb1b2cd9704db3c39e0e4e71e1b3b60730d9d86cec1cc738ec36766c0e60f38771c1b1d9b1ae43b3635a839d00d7933a6399b09b3b361d9b60731d9b0ecda0e61d68eb660e639c6c1db1b0ecd0e63b3361d1d38035c9e7073369366d3680793d88f8ec2766c6cd84369e4d7280
  decide +kernel

theorem part_lllllrlrrrllrlr : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrlrrrllrlrl part_lllllrlrrrllrlrr

theorem part_lllllrlrrrllrl : start.l.l.l.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrlrrrllrll part_lllllrlrrrllrlr

theorem part_lllllrlrrrllrr : start.l.l.l.l.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f8f0c38d4f3398e5b06d8ec366c6cd86e370d9c079c366e1acd66cd01ecd35a0ec9dc70764db306cce69cd039b5b301b938d99b98d6c36c6b80ec73366ccd8dc6c03da3c1d9b1c3ad8c3b36386d9b1839cd1cd81d5ccd9a6cd800
  decide +kernel

theorem part_lllllrlrrrllr : start.l.l.l.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lllllrlrrrllrl part_lllllrlrrrllrr

theorem part_lllllrlrrrll : start.l.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lllllrlrrrlll part_lllllrlrrrllr

theorem part_lllllrlrrrlrllll : start.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b39c7339c0dcc6e61d8db0d6b1b3660366ce9d07370e6e0d9b1b8de07369b0e6d3600f38da7439c6d381cf8370db61b35b0738d86e8d9b4366079c738738e60de87373381f0fa06e8dad8356cc6b59839d1b0dc6da1ad936c8738e01b98ec369c6c6d38d8369ce61b3686d39a39b06cda3634d9b1b10d9c7334d9a1d36639b3630da70e731b5986d368369b469a6ce36300
  decide +kernel

theorem part_lllllrlrrrlrlllr : start.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b71b8c36c73b0d9a0db86d8d8d96e40ecdc369cc39c6d3681bc39ba0f1cf40db1b3986cd8d99b306d9372d239c1b366c39a6b660da6d1b806f19c9ce3983c6e872737643b1b9c0736c36c35a4db2e4c6d47239b61cd9b06cb6636a1b54dac8e700738d39c730e5a69b4e360e731b38727363a730da6c1ad334d4da6d1b1b20d6a7366368e4e66680
  decide +kernel

theorem part_lllllrlrrrlrlll : start.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lllllrlrrrlrllll part_lllllrlrrrlrlllr

theorem part_lllllrlrrrlrllr : start.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6f38d83b50f70dc1db639c1e9bc00
  decide +kernel

theorem part_lllllrlrrrlrll : start.l.l.l.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrlrrrlrlll part_lllllrlrrrlrllr

theorem part_lllllrlrrrlrlr : start.l.l.l.l.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7e1e1d879d383c1cbb0ed68ed07b00
  decide +kernel

theorem part_lllllrlrrrlrl : start.l.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrlrrrlrll part_lllllrlrrrlrlr

theorem part_lllllrlrrrlrr : start.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1af98e0e5dc6b61b8d6c076738e70e71e38039f1cec1b70379c6cc7339c00df1c1e4771b61b60d6cd8d9b30db1cd80f36366d0e71b3681cf0dc369cd86ccd9c1b4da3666cc0371c6d8d6c36c6b606e39c366e0d9b1b361b3390736c36e0d6c6b46b8d6c1ce36366c0d9b1b361b63636c6c1ce36371b0dc6c6cd803b8761d9b873607c6cda1b6d0396cda35b236c6b64072db1ad1b36839b87873639c350e786e1b8d6c366c371ae61b306cd8db0db1b46d3683671cc6ce36400
  decide +kernel

theorem part_lllllrlrrrlr : start.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrlrrrlrl part_lllllrlrrrlrr

theorem part_lllllrlrrrl : start.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lllllrlrrrll part_lllllrlrrrlr

theorem part_lllllrlrrrr : start.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1f93cc1f073b3427b1f03ec3ce03cc7986dc6c6e36c0737335803ce1f30766c6c9b370d9b0396f0735a39b0da4dc74d9a1b636700ecd8d91e4e7347361b320d9ccd1ce34d99ccc13cd8d9b0e71b3606f0f0d9cd86d36706cdc369b301d9b86d8da1b36366d0371b878de07398d69d350da6c6ce0e6c74e61b38d9a7007363b0d9b1b346cd8d9b039b86ce1b8d9b41b36366c39c69b360366c6ccd8d99a1b34d99b0db1c6c6d38d800fc38f11ba745d9b1e1ccd0db8dc1b36370d69b0d9acd46d947303ca6dc56d4a0d6a9b4ad5a10372799a366c6cd366839b383d46cda11ce6e35839ba0dc6d36a139a6d1ad3586cd89cccd69a36669ac6ad0d5a9ab4366ad104
  decide +kernel

theorem part_lllllrlrrr : start.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lllllrlrrrl part_lllllrlrrrr

theorem part_lllllrlrr : start.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllrlrrl part_lllllrlrrr

theorem part_lllllrlr : start.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllrlrl part_lllllrlrr

theorem part_lllllrl : start.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l (by decide +kernel) part_lllllrll part_lllllrlr

theorem part_lllllrrlllll : start.l.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b9ad8736b40db636a0eb476d6074ba653aa1b39c6c763b0d836d68e6c0ea74732d4d96875681cce747386c3b4da35b0399ad351d03b1ca6cd1b5a35a683659b366c365b3621ad2d9b36186ad9ac6cb590da5b66c21b36366c635cd8e0d69ac6359366c72d1b566b06b4d8c6b21b339c4da66cc3667389ad36366b1a6c83655a6caa35a6b46b35036d35a19cce5a3ab5a0e669c3646b4b4d69a6a1b2d94d68d5c666a356a9ab6586c5acd6340f4b1d16ab33549ad51aa9aad30
  decide +kernel

theorem part_lllllrrllllrl : start.l.l.l.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1aad5354da65b4c9cad468f48
  decide +kernel

theorem part_lllllrrllllrrll : start.l.l.l.l.l.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ae4de173b0cd0eb169a6b4d474e3cc70d9a6cd1b398d9d8cd3366c60d9d5ad20da6ce6a87b40d4e71cc6cd9b19b36306b63ad2d6906b4d9ccd3399cc43d56b481a83974c6b4f6867b0c5b3ad0cf61883f8657b543d83487aad50353b2d1d1b3358d96b651b363ad2d06b5b28dd69681a9ace21d63ab435b3b0cf618b5d19cc41cfaa3d54398b943d56a81a0
  decide +kernel

theorem part_lllllrrllllrrlr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6bec533aa17662758b0e5d2ec4d435c96b366c738a6cd3716c836cb9c53ccb640ead947aa0e99ea3b439c366acd5a84e5cc6b688d969a9a9ad33413765b23ad07b2d91d06d6cb51d6a0f658e81d63b43a70f619ec31d3b074ec3a760d9c9cd9d073c1b33668d99b340d9b93723606cd8d8ec67631e70ec3c635a1d33a63d38761e70ee06b40732ec74365ab591b35b0356c6cb6a399a732d601b2cd963566356a6b4359a435969b363636763b0c6d90e6731b1b3b198db20d59a6a03d3b41d1cc765aa2733a635dc3e0a7569ce8640d5a91abd4c71ad95aa49aec910
  decide +kernel

theorem part_lllllrrllllrrl : start.l.l.l.l.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrllllrrll part_lllllrrllllrrlr

theorem part_lllllrrllllrrrllll : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x78f0d8f1e1e3d0366b46b61d4d9d3b03596ad68d0dc6c1b3636ba46b51b5a3680f1e1cc78f0f4781b2e9376235a6d0d99cb993cb41ad363666cc9b365b206ad366a34d56986e8d750d60d66c6cceb47436c71d723b03568d674c6ccd8f2c7606ad00d969b29b2d9365a1ad3535686cb4d4d5a6b0d0
  decide +kernel

theorem part_lllllrrllllrrrlllr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e3c3b8760dd9b06eb4da039c763c1e8f660369aba46b5a1e3c39e0ec6c761ce3b03666c66b4e5a366b0c399cc736363b1d81ad32d66b1ad106cd8f16cb1aba51cce63968d6a03b8770731b6b4d683da6078e34f661e06ec4e8d69b0d69ce86cd763c19ad8c1b63ad06ce70d9d8cec63366c60da796d206b4d6a366b0b69ad1cc46b639c366c399b3633661e5c835a7386d86cd8d9b1c6cc3ad2d9035a6b46cd85ad35a3520d9b1cec337618d5a365da272eb461ac035a6c9ce2d91acd93996c86b2d93596c8d5a6b41b364d96a35a9ab50d650
  decide +kernel

theorem part_lllllrrllllrrrlll : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllllrrllllrrrllll part_lllllrrllllrrrlllr

theorem part_lllllrrllllrrrllr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b5a36d0ecd85d9b08f1e1d9b0bad10e6b46cd9ad07366c2db3611b639b43b36175a20
  decide +kernel

theorem part_lllllrrllllrrrll : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrllllrrrlll part_lllllrrllllrrrllr

theorem part_lllllrrllllrrrlrll : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce2d66ba1b1b8d688e716ba8dd4398ea7651ab44355aa6ab0
  decide +kernel

theorem part_lllllrrllllrrrlrlrl : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2d934e714d5a7389d8e8b64356b469aacc5b26b29b2d4b5a4d9696c8359a6a9acd9399686aacb4d4d5a9aa0
  decide +kernel

theorem part_lllllrrllllrrrlrlrrl : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b99c36b3b039d7035d61e83c676386cd8dc64d9b1b33641cce9c366c738a6cd8d96c81d35ca36b6506cb56e86c6cd56a88d96e8f50d8d5a9ad10d99b26ca6b4b4d46cb5354d65a6a09ce39c366cb6475a0e719d96c8eb40f274765a3ac1d4cecb475a03a761d3b07386b36366c3a761d4eb41ab2d99355ca1b35a07638ec63b1d835b1ad1d8ec3b1d8356a359ac6ad4074ec3a760e70d9ec31b3986b724ed3a0d99d92736b27640d569aad0f47a86b40f19cc763b06cd8d9b0f38761e9d0ec1ad1e8cf587a0d6c01b363366c6359ac66c8d96d26b2d90d65ac9acb46b4d60d65b349acb46b64d96c86cb64d96366c06cd8d9b1c6cd68d98366c6cd8d8e71ac6cc0d6c5a6b1aa6b4b4d4d500
  decide +kernel

theorem part_lllllrrllllrrrlrlrrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d3b837386da7603746bac0e673872d35b0733c70d99b32733666c81ba39d41e4d9738dd10d69a6cc6ccd39935a5a6a09ccd8ec7439c6c765c8eb0399d31d33ac740f1e1e3c1b370d8ec761d3ab439835b1ba1cce6c06b4d6369b43998da66d31b68ce46b4e5b21d4b4e96366c0758d99d33660d6699b2d353500
  decide +kernel

theorem part_lllllrrllllrrrlrlrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrllllrrrlrlrrl part_lllllrrllllrrrlrlrrr

theorem part_lllllrrllllrrrlrlr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrllllrrrlrlrl part_lllllrrllllrrrlrlrr

theorem part_lllllrrllllrrrlrl : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrllllrrrlrll part_lllllrrllllrrrlrlr

theorem part_lllllrrllllrrrlrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d636b4371b3b168d79c2e90d6b1b5a06b46da6d473a0c3b1d86d3766c2ec47ad85a1b5a3ac0bd38e98435b472d93366cd846e8d5cc96e66c20
  decide +kernel

theorem part_lllllrrllllrrrlr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrrllllrrrlrl part_lllllrrllllrrrlrr

theorem part_lllllrrllllrrrl : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrllllrrrll part_lllllrrllllrrrlr

theorem part_lllllrrllllrrrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72d96b0db61e1cf0d8f2dc61cbc40
  decide +kernel

theorem part_lllllrrllllrrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrllllrrrl part_lllllrrllllrrrr

theorem part_lllllrrllllrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrllllrrl part_lllllrrllllrrr

theorem part_lllllrrllllr : start.l.l.l.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrllllrl part_lllllrrllllrr

theorem part_lllllrrllll : start.l.l.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l (by decide +kernel) part_lllllrrlllll part_lllllrrllllr

theorem part_lllllrrlllrl : start.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ba750f0d66ad19ad3665cc8d969cea33621b36a6ae5036c71d69b0ce63b19835a6cda1b36878f06cd95a3566ea3a70cb9690da9ab71991b6a0e9ab647356a06b56a35c8da9b991b535cc83a9d1ad4d5b20db3a750c6ba666c86ba7a1ce1bd036678e9d0bb1d8763ac1ac3a7473d06071ad366e86c6ce34366c732d365a0d9cad46b4e71e1729b38b50369a61b3669b0d9b2d350d9b2c6b4dd1ce169ccb50360363716c9ab3acd0b67446b4e4da68e65a732c1ab356a399789a6cb926cd66c3b0ad9ad1e1413966cdab50b474d34e9969a86abd1c53573625aa6b4d6ac366b54334d504
  decide +kernel

theorem part_lllllrrlllrr : start.l.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ae5a395cb4365a738e6c3626dc32e746d86d84359cb46ce99368d9b27341acd58d9a69b34d904d6b1d336986d4d69cb504
  decide +kernel

theorem part_lllllrrlllr : start.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_lllllrrlllrl part_lllllrrlllrr

theorem part_lllllrrlll : start.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lllllrrllll part_lllllrrlllr

theorem part_lllllrrllr : start.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8e363ad927a44d6cc73361cb675a31ce705ba63b08d6b4b40cd5d29ad3a9a684d69ad361c9a6b5632359b26b5936731b1b4dd23706a8da7334d37927a47382369b43d4eca29eca76514738ab5a54d56aa11b57b24e8d13d48e93d94ea8a79c51a46aa4
  decide +kernel

theorem part_lllllrrll : start.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllrrlll part_lllllrrllr

theorem part_lllllrrlrllll : start.l.l.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad35a8d99b361ba3639d873603766b43a71b2d43ac1e698d9d3698e0369ad35a875a0d66cd31a749ad35a366b1b35a1ad0e6b351b4366d1ad4c75035ac7334dc673069b33526b46cac6b35b26c6d30d6b533a42e5a9c6a9b2d4cd5135696ad48d9660
  decide +kernel

theorem part_lllllrrlrlllrl : start.l.l.l.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cb99396c8da63671b6368674e8d6cc74346e62d90e5a6a6cb64d683a97272d1ad26d8da3b1b0b5b31b46d6384e67317339886cb4d5365ac9ab40
  decide +kernel

theorem part_lllllrrlrlllrr : start.l.l.l.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cf0f18d9d8763c0d6c6cd8e6c1b39c1db4d0e1b34d9b1cc39b1cc3b5a61d980e71ce1b6c370735b0ece6d03a6d41ce39c366ce686e371cd80d9b39c1b8d9b46cdc81b366d0e6c6ce70d6a01adc35b83b8678c36b4d686d9ad06cd9b46ce0ceccd61839b46b46cdc8d725d988399e3872d6e3706e1ba88db1b86e635b0db56873a806acd698d66cc39d85c9a9bb0b7139721b52d35397272d01b4d6ccd90d59aad40db86d86b1b66c36c3b385d886d8db0d8db346da1d8b90738f0f31cec1d8db0dd61ceb01d3760e9d1b8f4035a66b4c6cd1b8b64e5c8d96c9cb90d69ad1ad80dc9b91b638da71ba30ed1b1b3981accd98d8e5a6a6b4d46b4c00
  decide +kernel

theorem part_lllllrrlrlllr : start.l.l.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lllllrrlrlllrl part_lllllrrlrlllrr

theorem part_lllllrrlrlll : start.l.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lllllrrlrllll part_lllllrrlrlllr

theorem part_lllllrrlrllrlll : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b70b5b135a59b6616b4ccdb4d08d6a69ad4e46cb39960e56a6ad4732f133997898da656cd698ec282
  decide +kernel

theorem part_lllllrrlrllrllrl : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d4e5a6a72d350
  decide +kernel

theorem part_lllllrrlrllrllrrll : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ae5c8da359b351ad366c0da6b4c6b46b4d9365ac0eb4746b35a35a6ce306b598d6c8d69b26cb59039b361c9b66c346b4d96b9c235a6b50d66b346cd5a06b59a364da9a366c6c9ad06ce367387339c1d8ced686d680e673a39cc730366738e70e71ce0e74753a1d68e8e7406cd8e68f33987661b398ec399cc73300d729ac6ad65a356cb40d69cce70d8e673a1b06cd8e66cb41b39978c8d5a7336716a06cd8d4d680
  decide +kernel

theorem part_lllllrrlrllrllrrlr : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b663672e435b1b358366c6cd686cdb03751cd6b06d8d9ad0e6d035b26e39c39c73833c75b41ba39d046d2dc64d9c738e70738e70e71ce06d306ace71ce1b319ce8e9d83c630d66a738e70e71ce0dc7387383581ad3995ca8d69b370dc3236b46d35506ae751d385e2365a79a3d6237474ea0e751d3b208d678e4bc646b4e7474e873a3878dd1860d69aad51ad39d1c66e8c91b5a359ab480
  decide +kernel

theorem part_lllllrrlrllrllrrl : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lllllrrlrllrllrrll part_lllllrrlrllrllrrlr
