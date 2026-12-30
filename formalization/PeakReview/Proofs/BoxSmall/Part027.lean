module

public import PeakReview.Proofs.BoxSmall.Part026

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7876 leaves, numbered 207978 through 215853 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrllllrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b3366366730d9c6e386ce367035a6ccd86b4d6c1ad35b0e9d80dab51ad35a35c9ae40d9c6c9ce38e47638e4ec71c87635a6a72d35a03666c6c9b38d8d9c1ce3939d186d58d69ad1ad35a06b9635a39b35603666c7363c1b3636706cd8d9a6d835b1b36075b0f43d1e81ad35a399c9cce43b31d61d98eb01b38e39c35b1e1e23b1749d98b0d69ad1cb4e5a1b3358d99b0e671b31b38d806b63c35a70d6c761d383d1635a6b472e4d68758ec3ac76039672c6b46acd5a8d9726b8e3900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrllllrlrlll pass_llrlllllrrrlrllrlllrrrlrllllrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrllllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6ccd6cc761d89d98e8e91ac3ad360f4b34c7435753a3a4e9631d661d698e83a74668
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrllllrlrll pass_llrlllllrrrlrllrlllrrrlrllllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x75d6c3d0f47a0c3af45983af4547a0cf663b30eb1d60cdd3a187ac761d63b066cc1eb1d615d3a28f58f0ae9d1418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrllllrlrl pass_llrlllllrrrlrllrlllrrrlrllllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrllllrll pass_llrlllllrrrlrllrlllrrrlrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6bc54d5b38e4e718d0e9d660e9ad661d3a0d3569b35a6a3a58d86b4d699b06b4d699d8ec1a6c35a6ccd81d68eb423ad345d27662c6cd1b4d68d8d9c371c6e0d6c6cd86db06cdc1b36370d6c0d99cc6b61ad8ec1ad8f30d69d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b35a6b43969cb46ccd98d99b03636c6acd5870dab51ab5359a6c86c7368e0e5a6b47339399a1b33663666cc366c6cd86b4d9c06d6b4d41ab356a365c9b38e436d81ad35399a6c8d671b26b4e390db560d69ad1b80d66cc6b361acd9c39b078b1b37486cb39639672c39b35606cb3c634e68da6c73681cd68e743d1e0ce9d1d3a18e5c9d8b1ac6acd69a8d59ad8c0f16674ba4c6b335a6b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b34d8d9c6c738e1b38f0dc706b98ec3b135b31d1d8835b39635a0d72ce58e59a1d9835a69b36c3c3b1c35cd8761d8e0e9d1d274b079669ac1ae59cb1ac3a835d2cd31d9875274e8e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrllllrrrll pass_llrlllllrrrlrllrlllrrrlrllllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8f42bac758536c761d3a1d3b30e91a6ce36c70d9c6ce0d9b1b34d86ce36703ad875b075a3d00d5d63b0a74b34cd9c7386b386b35c36707a3c3d1035a74e8cf44cd69b3361ad366c1ad35b0e9ad81e8a1ad3574d6c39c39d1e8303d1e84d5a6b4d4d69ad0f31d1d63ac0d86ad3566b4d6874e8eb1d81b06b4d726b91b398d9cc1d63ac26c35a6b4d68d731ad83b1e136075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrllllrrrl pass_llrlllllrrrlrllrlllrrrlrllllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrllllrrl pass_llrlllllrrrlrllrlllrrrlrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrllllrl pass_llrlllllrrrlrllrlllrrrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlllll pass_llrlllllrrrlrllrlllrrrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7a761e87a318ecd383ab1d43a9d69874e83d14
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrllll pass_llrlllllrrrlrllrlllrrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7a3d0aeb475a14
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlll pass_llrlllllrrrlrllrlllrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4e9fa261d3b075e8b30f419ad35a6b986b4d7307e3c19ba7430d9ccdd26069ae4d723b31b3660eb1d610d69d3730e9d835a6b661ad35ac0cd726b91b36635b30758eb083f159d3a2c3aba5983ad1d6833b31d98758eb061eb587a1e8f419d98ecc3ac758303ad1d68435a74e8f43d1335a74ec3a743a6b61ce8335c9ad1ad98d6b0763b086b4e719a66b4d68d69d0d07d166758eb0eb1d830ebb1c78981e8f420fa3d0f44ceb475a1d68eb4187575a3ad0eb47a0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad35d8f0f131b3365c9b38e46b06b663ad8c1ad35d38e4e718c3a75981e8b1ccd8db1ae91c399c6d8d3835a6b4d4d69ad0d8d86b4d59b19b03ad1d6875a3ad00d69d3b30e93a74633671cce1acd9c1ad3666c35a6cd81d68f0f440
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0ceb1d61d63ac18d9c72738c66cd69d0d86b4d8db1ad81b34cd698d6cd81e2ccd69d1d8e8635a66acd58e59b035acc6b69b01d35b30e9d0f47a06ccd98d99cc3666e31b33718359b31acd98766c3b3600eb47a1e8f419d8e8eb1d60c6ad63b0ec70d6c761d23d16366726cce46ccd98d99b306b358d9ac3ad1d600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ba743a53636ad46cd364d9b1b381b83749a6c6d3672c3703a7474e866c6b4d4e669a8d9c738738e7036cd69ad01d2e9336366ac6cd1b674c03e2cce9d1d3a1875b3075d8bc4c3ad6035a6b473398e6721d98ecc3b31d980e6b61c6ce1b638dc1ad39672c36cd58366d839b1b686b606b4cd59ab1ad0d6cd835b4d1d835a66cb64d9c72358769b06b5b18e81ad35a3969cb43666cc6ccd9873638db470e671b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d68e5c9cb90d99b31b33661b6374e838e6d5a870e9ba741c736ac380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ccd8d70d9b1c3666c6b61ad8f03a761d3874e8c35a6b472d39686b935a359b31acd60397272c6cd1b35a6a356a6cd8d903c71c9d8e391b31ad353969ad0d69a9b363c06b4cd6c6b603666cc6b706b63b06b663cd0d69d07a2f446cce6399cc3666e31b33660d66cc6cd61d6c3ad01cb3a58d68e5a6a6ccd8d9c1b338d9366c71d8e01d2e93a58ce66c6cd86ccd98d66c1cd8f0f4780d99ab3658e59cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b63969cb473398e66c0f0e6cd961c36c6acd9721e1cda3835a6b472d39686d8e39c3671b0e6d1e1b386e38dc06d9ad35a06cd58d972738e436d5a81ab356a39c71c9ae38e436cd69ad0366b46db00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6cd69ad0ec7613635ad351cce6399cc3666e31b336606d836b4e874e89b1b56a399cc6cd86ccd98d67303703a74763b066c6b4d68e67273390d66ce1acd9c1acda66c359b36036b4d68d69ad01d3a3b1d833635a6b47339399a1acd9c359b38359b361b35c06e99ad35a00f66c3ad83ad875b033a7474e861eb475a1d68f0674e8e9d0c1eb475a1d68f419d8ec3ac75830fa2ccec761d63b06035a6b473398e67307663b30ece1d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8e3746371c6e30dd3a3a741c6d59ab50e1b638dad8703569ab53669a8d8d86b4d699b06b4e719ce3c19b30d69acce60366b4d686b4d68d6cc6b6603c6731ccd86da38d9c3671b06d368dc366c366c70d6c6b4735b06b61b339b0ec06d8d69ad1cb939680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e3398f19cc36acd69a871b68e1b66ac38dc7035a6a72d35a1b336364d99b1b381b86b635b0dc1ab35639672c370d9b1b06ccd8e66c3671ce1b38e0d6c71ad386b63b0e9c0db1ab535a6b40d9cb1cb3961cd9ab0365c9b38e472e4e586d8d59ad3506d3639b4036c6b4d68e67272e40
  decide +kernel
