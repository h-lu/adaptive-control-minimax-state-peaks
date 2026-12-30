module

public import PeakReview.Proofs.MixM4.Part0056

/-! Mixed root 4, leaves 1119764 through 1139450 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrrrrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b38e356a6c366ce0f1c3996ad386b513c65ca6b638cd6c711b1b363634d9b1b1a369b46cd86d9b0731b5a366c36cd8398366c1b395a8d8e56a6d8d8cdb1b186e06cd8e6c1cad36717388cd9b1b16d389ce366c36ce0cda6b46da11ad0d9ab466ad36c6c66d8e2360c34
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrrrrrrlllrl part_llrlrrrlrrlrrrrrrrlllrr

theorem part_llrlrrrlrrlrrrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrrrrrrllll part_llrlrrrlrrlrrrrrrrlllr

theorem part_llrlrrrlrrlrrrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce3c9e0de1d3e40ecd86e0f63c9c771c3e380ec6cf2700f276c707936d8e0798ecd8d836d86d875cc6d8073a39e439d98793b63806f8c6ae46cccd4d9c3666cc6b1b63c03d6c7607b63c076b46b35a1cdb40ed362d935cc6d803b3c9ab907b6387c70771c3cdc36c0039673e43d987b63603783cf30706e6723969d3639b03a379863d71b07ad8da075b46ce39361d36c0f69d01d4f9839b1ce1d9b01ecc3d9b1b03b636c39c1eb98d6c037b0753d9c003b38d1f1e1ce06cd8dc6f20ec6c3d8e9d1e63e380ec7601e2d3e19c9e3b8e0f670eec36037b03bae41e00
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrrrrrrlll part_llrlrrrlrrlrrrrrrrllr

theorem part_llrlrrrlrrlrrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d8db1c371b1b8d876c373036699b359b06b71b0db34d981b36635b3366c06d3a96b588dd1acd8d0d9b46cd80ec6726e7438d93671b1b3b0d9c1b66c1acd99c9b3636701acd99a3636cb40399a738e7073636371c366c6cd87366c06db1c6cc0d9b61cc66ce6b50e6391b4d6a35a9ab664366da0d35a72ad51b32d9c4d69b16cb4da21b68d9ad41e306b53634d356a6ccb6711ab4d996cd886cd6a366ad41b30d996cc9b1b26cc6e362d786c4db361b19ada6d0d634366c6c66d8d6c39d8346cd8d9b0e4d9b1b361b36366c1b30356cc9b32d9b11acb664d697363620d9b01ab94e6c785b370dc2359738d89ad339b1ae646e1a03972a72da711ad53a3674f486d8535a9d1b2ea64d6c886cf2a76640
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrrrrrrll part_llrlrrrlrrlrrrrrrrlr

theorem part_llrlrrrlrrlrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7962cd5ca6d8d8b6e1b11b1acb66c6e1c8d666cde0db0d98361d3a8cd5ac9b039e87671c8f8e3701bcb074e7660e1ccb4dc6c5b388e369a5cc9e3673839c3c636cd86c61b0f29d466ce2d99380
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrrrrrrl part_llrlrrrlrrlrrrrrrrr

theorem part_llrlrrrlrrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrrrrrl part_llrlrrrlrrlrrrrrrr

theorem part_llrlrrrlrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrrrrl part_llrlrrrlrrlrrrrrr

theorem part_llrlrrrlrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrrrl part_llrlrrrlrrlrrrrr

theorem part_llrlrrrlrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrrl part_llrlrrrlrrlrrrr

theorem part_llrlrrrlrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrl part_llrlrrrlrrlrrr

theorem part_llrlrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrl part_llrlrrrlrrlrr

theorem part_llrlrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrll part_llrlrrrlrrlr

theorem part_llrlrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6f2c5c9dcb4e19d627c90cf2cf1721833e5a33a44
  decide +kernel

theorem part_llrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrl part_llrlrrrlrrr

theorem part_llrlrrrlr : start.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrl part_llrlrrrlrr

theorem part_llrlrrrl : start.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrll part_llrlrrrlr

theorem part_llrlrrrrll : start.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7a9f3cc50a3656ca6cf51f28715d68ead0d8a367ca38dc2f2b51e65cc873ad04d832d9725b53ad0cad69cb6451b2d933ad1d5a1d68eb415b536cb0dc28646cd2d9a4dce39c2ecb91d9721d68ead411b9c7385ecc8f6643d47aa086e715d4ea23738aea7510716cb64f2d1e5b21d68ead416e54db2f10dad1b56a08ecc9ec5cc8eccb990ead4755aa0b6cb9c46ce65b21b56a8daad504359d3a2e9d11ce9d174e883c20
  decide +kernel

theorem part_llrlrrrrlrllllll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ad62e656a738ad4356b16cb4d9688
  decide +kernel

theorem part_llrlrrrrlrlllllrlll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b63a365b26b643a5b63a0
  decide +kernel

theorem part_llrlrrrrlrlllllrllrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd6366c6cd84dad8366c35b16cd365b09ada435ac5b363562735b11b3361ad3669b36136d0d9b0356cd8676389d35b446b4d9a366c6b39863ad36681ccd35730cdd384ea5b63b08d96cd19ab66356a31d365b1b2d901ad35a365a6ad0d5a6ad1ab4d680
  decide +kernel

theorem part_llrlrrrrlrlllllrllrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7336399730da6c6ce1d336369b0723a9b363996c0d5b346d38e98d9c5b4c1d5b340d99a738d87272ce668d9b1b360e46cd365b0d99b1b38e6186cd366c3671cc6b3661c8e9b36365b00d9b16c9b38b646b6362da6c4da6c5b3886cad53656a3665cc9b2d903ab91b36366c1ad8da1cc732d9b1cc369c3e38721b4d8e63726d1b4d835b1b60ead91b366c366cd81ad8db0399a6d33986b4d9c35b1b4d83a701ae4d6730d69b361b360d8ea6cd8d9b079c0e59b90e99b1b4e1ce36396c1ad8e1ab935a6b835a6cd86cd6c0d6c6d07333671cc369c3ab91b36366c1d380738b4e7168d9b1b36176389b3636c2e9c43656a6cad46b6368b9c4db1b45cc80
  decide +kernel

theorem part_llrlrrrrlrlllllrllr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrrrrlrlllllrllrl part_llrlrrrrlrlllllrllrr

theorem part_llrlrrrrlrlllllrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llrlrrrrlrlllllrlll part_llrlrrrrlrlllllrllr

theorem part_llrlrrrrlrlllllrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b38d371b3836c70dcd8db07383cc9b4e1ace639c390d5b38d1b4e1cb6369c399b1cb60e9c1b58d96c6ccb990373637078f1c1b36398d9b8373639b01cba4da1ce3366c369c359b46cd8e6c1b4c3b2731b36398d66ce0e40d9b15ca6cd8ad946b635a2d9b135b1ad16cd886cad53656ca36715b29b362b6503c9d1ec760ec742eb6c1ce11e4e8f1e8e17b1d8274e8b941d53656ca3aa6ab540d66cb46cd359b09d6b06d9a6cb60e1ab6668cd59acd4636a6ad9a2359ab46cd3666c275ac06cb4d968d969b2d0d5a9ab51b2d365a072f1363b3466c74c397389b1da6d82d5b346358355aa72d39686ab54d56ad4035b2746b64ea1cba9c0
  decide +kernel

theorem part_llrlrrrrlrlllllrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrrrrlrlllllrll part_llrlrrrrlrlllllrlr

theorem part_llrlrrrrlrlllllrrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8b5a6b44d6c8d96b4d689b364366b16ad8d96c89b2db11b4b669b36135b20d6c6d835a6ad46d8d6a26cd9ad06b46cd8d9b0d9b1b2e60e6b5a0d5a1b34d9b0b69d44db1b3688d9b0d9b1b2d86cd8d5b30c6d8d5b1ab641b33581ce0
  decide +kernel

theorem part_llrlrrrrlrlllllrrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9730d996d31b2b6710d66b46cd8d96c0e667330e66c733619b363670d9b1b4d8346b4d9a3366c6cd860e669b33619b3366c36999ccc391ad3668d9b1ccd846cd8d8d9b1b06cd8e66c35a6d1ad3687332d69b40d6b1b36399b03671b1ccd80d9d31ad83666c6cd8d9874e1f1e0d1b34d9b0ec75861b4cda635a6c6d3835a5ad4d686b62d69b4436b46cd98d66d301cb369c359b1cb60e9c3ce1c8d96ccd8731e3c30d6a6d1ad3686d362da6c46ad8e66c356c7338d83b1d06cd399cc3596b4e1ad2da6c406cb4d968d9b1b61726cd8db0b90d969b2d1b636c2e7136c6d85cc81b636c0
  decide +kernel

theorem part_llrlrrrrlrlllllrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrrrrlrlllllrrll part_llrlrrrrlrlllllrrlr

theorem part_llrlrrrrlrlllllrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d96c359b1ab18ea6cd365b0356cd1ccd8d996cc1d5ad036669b363661ce1d5a36c6d831ad365b0d9a6d861ccd8d99730d9b1b31cb366c1c8ea6cd8d96c0365a6cb46d8db0b64db1b16c86cad4d95a8d9b16c9b362d903997272dac39c2d9a6cd86c1cb9358ed3b074e179b0e486ad4d5ad0d56a9b2b65039b35a19db09b3568d69b3613b60e9ad356c1c1acd635a6b4359ac6b4d681cad35b1a70f15a6d9a334e6835a6b3586b4d66b00db1d1ad93a874b9c0
  decide +kernel

theorem part_llrlrrrrlrlllllrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrrrlrlllllrrl part_llrlrrrrlrlllllrrr

theorem part_llrlrrrrlrlllllr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrrrlrlllllrl part_llrlrrrrlrlllllrr

theorem part_llrlrrrrlrlllll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrrrrlrllllll part_llrlrrrrlrlllllr

theorem part_llrlrrrrlrllllrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d4e356d8ca6e5436730
  decide +kernel

theorem part_llrlrrrrlrllllrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8e366c6c369b1b3639c0da5a6b62d91b2d9365b20
  decide +kernel

theorem part_llrlrrrrlrllllrrrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab694d96a365b26b643656b6326ad946b6535a8359ab46cd8d5b09b359ab41ab4d686b58cd9a6cd858d96b358c1ab662d5b1ab44da6b36688d96a6cb6435a6cd366c26d6b06b4d680d6c9b4731ad4da369c1ab694d96a365b26b643656b58a6ae51ab6535a80
  decide +kernel

theorem part_llrlrrrrlrllllrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad8cd9a6cd8635b1ad630e9ab5a1e8366c6cd8d706d3667306b4da6c1b3399b18d6d30359ad1ad356873359b40d9b1b361acd9c359b06b58d9b1b33606ad98e66c6ccd83ad606d3935b1c6e30ea69b2d6c390d9b1ce1b3636706d3669b3601b4d8da6c399b0d5a6cb46d36369b01b4d8d5ca6b4366c6cd80da6c9cda1b1b2d6b18d6c8d6c9cda06ce6366c1ad62d9a6cd86396d2369b49ba0d66cb46cb6355b21cd9ac1b33986d2d99b34635b48399acd86cd80
  decide +kernel

theorem part_llrlrrrrlrllllrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrrlrllllrrrll part_llrlrrrrlrllllrrrlr

theorem part_llrlrrrrlrllllrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b62b666cd19366c5b4a366c5b3589b2d9b10d9b3196cd8d9b0c9b2b66b146cad66cc535b16ca0d9b1b2d91b36356cc26b63569b2d41b2d365a1b2d365a8cd9b1b336163695ab4d96a21b3399b0cd5b31b2d44d9ac6cd366c2365a9b32d90d9a6cb61b3363667309b3669b2d41b2d365a0365b3626b46da361ad8b6535b235ad26d06cadb14da5a8d9b16d272db10da56b3668a6ad946cad6c5365a80d69b26d6b06d9b0db06b4b6935ad88d9a6d81acd5a3365b1b2d918d96b35688d6c5b36365b0c6cd8d9b10d59ab466cd8d9b0b1b2d5a6ad186b58cd96c6cb646365b35881ccd8db1c730d6c6c9b61b366c36c1ad8b64d6d2366c9b600
  decide +kernel

theorem part_llrlrrrrlrllllrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrrlrllllrrrl part_llrlrrrrlrllllrrrr

theorem part_llrlrrrrlrllllrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrrlrllllrrl part_llrlrrrrlrllllrrr

theorem part_llrlrrrrlrllllr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrrrrlrllllrl part_llrlrrrrlrllllrr

theorem part_llrlrrrrlrllll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrrrrlrlllll part_llrlrrrrlrllllr

theorem part_llrlrrrrlrlllrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab52d95a6cad0d6a5acd9688
  decide +kernel

theorem part_llrlrrrrlrlllrlrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2b671356ca3b1d864d96cc9b2d91ab65356ca0e5d386b91b16cd8db0d5b326b5435b1d1b398d6c0e59cb426cd8b96b4e1ae986c474b4d8d5b326b651ce29b3636c35a9ad40d9ad4e8e54ec71b4e80ead47609ad368b5b1d16ad936c89d32db1d11366c5aba53688d995ad8db0da6d0ec71ce0d689b2ba71d3a1b91b1035a9b478e29ad93a3aa741b2b66c4d5b28d9d3c86cd87624d96cd89b2d91b2b99b1355b280
  decide +kernel

theorem part_llrlrrrrlrlllrlrrllll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4dc39a366c73435b386d0d9b0d5c9ad399c1ad366c369b3606cd8d6c1b30d9d6c1c6ce386b35a36356a6ab5436c66b4d81e396c8e6b43a71aad51b356c076338d9b361d874366c66d366c0d9acda1b360d5ca6b4d9686b4d355aad435a66ad4d8035a6d386cd86d36c39b0d9ce1cc36c70d986cd6cc6d0d9b63c3b183b319b31ce363661b3636c1cb4d68e5a6b0d6ce1b4039c5a738b46cd8db0b9c4d9b1b361763886acd95a8d996a6e362e640
  decide +kernel

theorem part_llrlrrrrlrlllrlrrlllr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cce3670db1c39c66e31b4d8d986cd8dc0e65b36361ad8d874cd8da6c39c6c74cd835b1c0da6d1b4e1b2d9c1d63636399c366c6d81ccd399a35a9ad1ad3686d362d69b403a726cd6391b8cd8db18d66cc6cd8e61b4e06d98da9b638399b1cb61d336399c36980e6c6e17363709b36396c2d9b1ad846cd8d9b0b66c6cd84d9b1b3619b36366c21aad536715cca371c5b8e26cd8d62d9b1ac40
  decide +kernel

theorem part_llrlrrrrlrlllrlrrlll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrrrlrlllrlrrllll part_llrlrrrrlrlllrlrrlllr

theorem part_llrlrrrrlrlllrlrrllr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e4f30e9b8c6d636c703b361db1b06e6c70db366b435b600d9ada1ba3c9dc60359ccb946ae539b1b85cd8f086d8dab503b16cd731d0ec1adb1b0f31cc399a6b8d9ad0d781ec70eb51f006e4e976c70f8e3901b563569b638b990d9b5680
  decide +kernel

theorem part_llrlrrrrlrlllrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrrrlrlllrlrrlll part_llrlrrrrlrlllrlrrllr

theorem part_llrlrrrrlrlllrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b63636a6b69c5cb41cd8366d61cd8399e3878e0f1e386c6e6c6e0e71e381b8d66c3a791ad370d97301b2dcc730da6c6d399c371c6d8e01d2d3719d3a0e5b26d1ad9c3a26ce70db0d96cd89cb640d9ae5396d3806ace656a8e656a9b6362b99436ad1acd56a81d96e3708ed90ed2ec761476a0eab5476a80
  decide +kernel

theorem part_llrlrrrrlrlllrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlllrlrrll part_llrlrrrrlrlllrlrrlr

theorem part_llrlrrrrlrlllrlrrrlll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7715b2356a6ad4d5a86ad4d5a6ad036359a6ad8da706cd98d9b0790d6c66b6365b0c6b9b11b58cd9a6cd86366c6b6306b6356c6b643b60d69ad0d9ad1a6cd8d96c3473369ad181ab5395b4da28d56a9b63a2b671686ab54e655d38b501b2e4da366cd86d835b26b46cb939b80eb46e334da1ab568e65b3600d5b26b4d99c1ad33569ab50d699acd6341b1ae4d95d23669b35a0d9b31b360e1b5a6d0e3d44d99d9b075a38356a6ab51ce2b6539c573286ad3568d56a6cad40e5729d371721aad53995738a8ea9aab6540e56e26b51ab718d96a1b9b0f0d68d8e56cd8d1b2e507574a356a6ad4d5a86ad4d56ad400e7169e38b46cd8d9b0b71366c6cd85b88738b4e7168d9b1b361763b09b36366c2db1d840
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrllr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b2d4d68d6c9b435b29ad1b2e535b20e6e1c6b472dc4d686cdb13b0d68db361e1acd60399a6d33986b5368d69b435a9ad1ad4d680db1c7631b36c4db0db1c1adb13672366d1b631b366c0e66cd631ad91ccd9b18dc7207536c71b6386b4da36c700d6a6d1cc738d8da6d06cd8db07364ec3b18da6e46d3c0d69ad1ab4d5a1b4cd69ad01ad3a3698da6c5b4e0d69b46d386d8e3635b26d06b636c06b536c8db26c35a9ad1ad3683656b35a31ab6472d9b18d96c86cd93b0d9ac365b3631ad90399a74cd1b2d4d68d6a6d0d6ca6b46b53680366c6cd85b636c26cd8d9b0b6c6d846cd6366c3366c6cd84d9b1b3619b36366c21b36366c2db1b1366c6b616d362366c6cd85b36366c26cd8d9b0b66c6cd840
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrrlrlllrlrrrlll part_llrlrrrrlrlllrlrrrllr

theorem part_llrlrrrrlrlllrlrrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x735b33839b439ab56a1b6a0e6356d326b4d667306ab54d56a732b50d5a9ab4d56a06c371b67071b70c6b4d95aa36c6c66d3631ad9c3634d6c6c60d66ad1ccd36681ba5e623cba43738ae714756a06b4d9b1b60eb36683b33661c35b1c7366c6d81e66c3ab40e656a6ce8b546cb635b0cd6c6d18d9b1a6b635b2306ab5355a8d966a9b358ce7140db8a793cc5b21d53b1d196b4d68c8ea9aab9c5403b8e1b8e16d35b30f1b43699ab56872e6703661ccd35ac6b4d686d36703da3875a8f20dc766c1c736386ad3656a3669b4d8d3650d66ad1b356a06e5d239ae436ad546d6a8039c5a738b46cd8d9b0b64d9b1b3616e21ab9c5a39b1c5cc9b36366c2f1c40
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cda39b0b9b1b84d9b361b3685b36366c2366c6cd86cdb066cd9b0d9b431b36366b0d9b1b360cd69b361b366c1837197326cd8dc2e6c6e11b36362d9b1b1366cd86cd866cda366c20
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b5b61b0d99b36c370399c6ce1b37436c1ba38dc70db19ad355a86cce7180ed8d9b0d9b06d9ac6d35a1b39c06b5356a35a6d90da6b46cda0db361d6c1ab4e65a86d35a68d5acd6341d8d6ad439b356a00
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd6ad1ad395aa1b4d6b40de471b386b5a35a732b54369b35a035b29b2e51b362d99366cd886d4db23635b29b2e506d9c3c3ad84d69e707670f03569ab46ab53656a1acd68d5a6ad403a6d1b362d69a1b36363730d9b1ad8d606cd6d0e746e81d9c33b13669b2b561b33634d9c6366c6c6cd8db0c1b3568d66a6ce33671806cd636c6c4d9b35a0d9b36366c1db03596cc9b366c46cd6c6b436cd80d6c69b36366c34732d9b1874e63669b361cc366c6ad68d81b3634d9b1b61a3665b363435a6c6ccd98e61b362d9ad1a00
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlllrlrrrlrrrl part_llrlrrrrlrlllrlrrrlrrrr

theorem part_llrlrrrrlrlllrlrrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrlrlllrlrrrlrrl part_llrlrrrrlrlllrlrrrlrrr

theorem part_llrlrrrrlrlllrlrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrrlrlllrlrrrlrl part_llrlrrrrlrlllrlrrrlrr

theorem part_llrlrrrrlrlllrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrrlrlllrlrrrll part_llrlrrrrlrlllrlrrrlr

theorem part_llrlrrrrlrlllrlrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b63669b360d6c6d836d68ed06d8e0e65b363986d8da1b66c7360e70369c69b4d8da706cd8d6c1cb935c7630d9ac6cd6835b1b606ccd3699b4c366c731b4d8da6c1d380d9b1cd8dc1b8e1ce3c70f1c1ad8d8dc6b60db1b60db68db074e06b639c35c6b60d9b1b60d7273706d35b0e6d073636c0e65b363986cd8db07336396c3671b1d3360db1d00d9b16c9b8dc2d91b36366c2e71366c6cd85ce21ccad4e715a8d9b1ad85ce26cd8d96c2e6c40dbd31d82eec1d8ec11b9727625bad1e83b1e086d5a8dab940
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73398e6366366c7363706d8e1ce3c70e9c0d9b1b2dad0e5b21b63c35b31e41acd9a369b1b368366d86d836731cdd06d335a6ad0e5b6300d99738e70e4d986d3c636748d69b363986d8e1b38da70db1c0359ce2d1b8e2e539b1cd85ce21b56359b8e2e503b32d91db3621d5a8ed40
  decide +kernel

theorem part_llrlrrrrlrlllrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrlllrlrrrrl part_llrlrrrrlrlllrlrrrrr

theorem part_llrlrrrrlrlllrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlllrlrrrl part_llrlrrrrlrlllrlrrrr

theorem part_llrlrrrrlrlllrlrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlllrlrrl part_llrlrrrrlrlllrlrrr

theorem part_llrlrrrrlrlllrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrrrrlrlllrlrl part_llrlrrrrlrlllrlrr

theorem part_llrlrrrrlrlllrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrrrrlrlllrll part_llrlrrrrlrlllrlr

theorem part_llrlrrrrlrlllrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b8dc2d939b1ad85b22d9b1b3615b63c29b36366c2b6c6d850d5a6d8da2d916ccb993671b16cd888
  decide +kernel

theorem part_llrlrrrrlrlllrrrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8db30eb839b1e0dad1b35a86cdc0d9b86e0d9b36359c86e8db3636606cd8d9b06b4e65cc8d5a9ce38b9b1b10db1b56a06ce7439b036666cd8e70d1b2d99b3186ad66c635b21b64d9acd8366cd835acc6b641b363686cd8e5b0dc6e1b3872356cc6d336365b20d5b1ccd8d96c1d9a6cd0365b49ccd6366c6d861b363669369b36365b00d997326cb646b2d99365cc86b4d96c8d5a9b2d9036731ad80
  decide +kernel
