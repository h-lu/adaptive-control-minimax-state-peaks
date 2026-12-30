module

public import PeakReview.Proofs.BoxSmall.Part040

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7946 leaves, numbered 317204 through 325149 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x763cd83783ce1b6a6cb5073b03a766e41ec1d8dcb64e5b8e039e700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6e4dc8eb1674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1d8b3a58d68
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad39d19e899ad3a7519e8c66b4e9d8749d3a319b3366359b0d66cc6b3660ec7878f00d69cb34cd66c6c9b36367078b035a7a334cd66ce1acd9c1ad366c35a6b6078a1ad356cd639c39d1ce0c0f47a1e8835a6b335a9ab659cb1874eb4c1d35e33c4c3a750683e2cceaeb61d6875b0f41875e8f43d13075e8f43d130eb5061b35d6a3d0f47a0c0f450d69ab5a6ba751d273a31874eb3074d7a2cc3a74183abaeb47a1e8f41875e8b3075a3d061d7a3d0f44c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e8b33e8f0f44cec761d8ec1875763b0ec783075763b0ec7830ebc78789818d9a672cd8d399a6a7336367073c39c39d87380d6b63966c0d99ab3658e59a1d9b035a66ce363670d71b86b3839d1e1e886b9672c6b41ae5c9ce391a3ad303a759874e874ea303575b30eb43ad47a0c6aeb4d1d1e6276698e8ea46cd03575a3ad0eb47a0c6b4cd666b63b0e9e0e9d874e0d1e59cb1ad06b966c63b306ba747a1e8c63b34d83acc7507a33d106bd1e87a2635d662e93a5d2340
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b371e1cf073c39c0f1c6e3878e371e06cd8d78f0f1e06cd9b1b361d8ec0359b31b358e6c6cd8e6c3b1d8035a6d8d9d8ec3b1d806b4d66cd8ec7878f000dcb3961b363b361b99b1b361ce38e71c073b3606d8e6cb93671c836da07668e738e39c70dc786e3c039e5c9cb903a6cf1c7278e3906dad003726c74b34738f0e71ce0e71e1ce3703666cc6cd8cd9ab51e33c41ad8d666b63606b4d99ab53723c5835a6b669806cd8e5c9cb91ab66b60ec3b61d0d6e3966c1d8766c3a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ce36d1bb306d8ed06e37436c780d96ce1ce39c706ec7613636cd8d9c3671b381b66b4d680d9e29b1b3671c9ce390dad69a80d9b1b39e1cf0738e7039ad35a35c9ad01b33636738cf18735a6b46b4d6800de2e4f161cd8ece5c86db0763c1b5a36d0e7079726c36ad4d5a83b1da0dad1b66ac1b6c00de26e4758e8e93a747487336399b0e71b1ce3983666c6cd9b0db606ccd8e6c6d81b33639b1ac73674c0d66c6cce6c01b35a36c9b91b36c3c35b1c399b68761d8e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ecd0f0ed13d1c7623a59b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6d36c3a6d60ed8768335a6e70f83b1e84d9b1b3986cd8d9ce075a3ad086b4e71cdc1e39c1e8f426ce636730d9ce1b39c0eb475a10766763b83c760c3e3c3e0cf3879c1dc3b81818
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x73c39c39c73834d9b1d8ec1b3636c6d81b4e9b60d69cdb01d6a3ad83ad1e80d9b1ac763b0dc3a761e0e9dc1e1ced0f03666acd9634766c1d698e86b9c6738c63ad343acc7403966c66cd8d9b0d6c6cd835a6cd86b4d6c0f47a1e886ccdc71e386dc3c3b11d98ba4e9603c7878c66d39b60da736c0d9cd86d36c0f47a11b34d39e6c1ec1cdb360f81cece0f60de59a1e06bc598eb30e9d0e9d987481accda6b61d35b074d6c3a741a3576c38ec4ed1c748e966c03a6bd19a61d3a875a8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x752e93a58c
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e8bc4ceb475a1d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4f46699ad3a59a66ad98d9a66cd58d835b1ada60d69accd59ce31a1ad35ad303d160d69ab5a79874e874ecc3a741835a6ad69ae719ce3c1874eb3075e2cc3d061d35d3a3d0f44c0f450d69aba6ba59a61d3a874ea39d060eaebd1e87a261d6a1d6a3d061d7a3d0f44c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1af1e139c73c1e39c1da3b423738e4e71c86e4dc8d9ac798d9b3c371e839e1b3c01b3e198eb1ccdb1e86d3c1b3c3a7007363a6e71cf078e700d9ac73673c39c39c7800399a6cdc3673839b86cdc0eb475a11b39668f61c6ec3c1e2f61c1ace71ce1e3c18d9b93723a5d274b035cd8e70f1e0c6e59cb1ac0d7c331b366c6b06bc598f2cd8c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb9c3723d1e8788dc7387363a7606ce70d9ce81d5d3a28eae9d143ad1d680e6762ce5878e39c783c71bb0f03726c69b2d9a3671b360eb875875b0f406cd8d9b1b8e39c35b1c7881cb396335a6a6cd8d9c1e3c3c435ad8e59cb01cccd9c6cd8738e6c1e8f43d10d66e4dc8ec71d274e8e903599b370d9c366e1ce0d1ae59cb91b3400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ccec761e3c0dc786e37073c366e075a8eb50ed1d680d6e3c3c70dc71e381cbc4e5e235e3c3e06cd8f3879c1dc3ce01dc9b90d9ce370e71ce0e71e1ce37006cf1e1e236c9cb647670ece0f361d6c0372cd86ce71ce1ce3c1ce370e6c7801b6399d8ec3c7603b386cdc78738dd81b8f4371bb0035a6e70dce0ed1da1d8f407668e71cd8dd836c7836c6ed06d8ec000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6d8f60dac78371e874e0f458
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x763d0f1e0ceb475a1d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6bad1e87a3d063666b663b0ec7435b31e61d3a0d60d7a2cc6ba59d2c60d69aba7661d274e8c61d3b34c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6e3d8371e0dc786e3c0f467a23671d8e1b38ec706cd8ec70d9c6d68e06b4d66730d69ad83ab661d6c03966c6b4738d8e71b0f1c6e1ce370369a7366c1adc1ae6c3b06b4cd6c6cd0f36835b347600ec71d274ba469b38d9c3671ce0d9c6d386ce36703a6b61d3b075b0f406b3399c726e38e707638e93b17480
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x73a370e71e0e71ec1cd8f80e9d69874e874ea3d0399c9cce4733c636678c1ad369b1b0d69b3360d69ad3361ad3666c03c5c9cb91d2cd872d35a399b1ccd836c71b386ce3c1b358dad0d6c366e1e00db1e1d89d8e3b11b347339399a366731b339835c6cd86b35c1ad35b0e9ad806b4d8d59b2d91b8e393b1c7880
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1d9b18e8ecc4eb31d1d2358
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1d78b30f43d1e833dc3b60ec76833cc798763ac187ad875a1da3d06798f30eb1d8307b1d878f06763ac3b1d60c3e8f43c4ceb1d61d63ac1818
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad36699aec7878f063666cb939c7235835e2cc766c60d78b31ae9c7274ba461d3ad303d160
  decide +kernel
