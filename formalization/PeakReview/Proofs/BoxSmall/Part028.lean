module

public import PeakReview.Proofs.BoxSmall.Part027

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7972 leaves, numbered 215854 through 223825 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b74e838db61c36e91c6db0c39d3a3a741c6d69ad1cb4e5a0e1ce9d1d3a0e36b4d68d69ad0703a74569ae4d68e6731cce60eb1d61d63ac0dc1d3a2b4d69ad1b398d9a1d8ec3b11b06b4d66cc6b3661acd9c359b381d63c3d1e06e9d0dd3a035a6b366366c366b87360f1636c6e900d9ad35a1ae4d68d9b31ad980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1af4598d752ce9630e9d660e9d661d3a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b34cd5b3639c39ac73831ae59cb91cb341af17898eb4d06bc787898d72ce58d0d6a76607a2c35d98b3b31635a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d3599b2e4dc71c8ec71c9d8b9075a6c1ad9cb1ad0e86ccdc71c9e38f11d8b3a583ad360f2cd8d61d07a59b1a3a3a93ad31d1d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x753a3a4e9d1d23369ad874ec1d36c3a741a6b3670d66ce0d66ce1acd9c0eb475a11db0e3a4ec5d23a59a36d1c731b38e61b58e3670d9c7381acd8e66d835b1d835b1ad9b06b63b0074e8cf44cd66ce1b3661acd9c366b07a3c235a69ccd8d93671c6e3835b1e1d274e8e901e8f43d133b361d9b075a3ad063b1672c69b36370db1b8399b1ae0d99b61b4db41b33635b80d69ad69874f3074eb30e9d00d5d6c3ad0eb47a0c6b4cd9b1e1d8e1ad8ec3b1c1d3a334075e8f43d130f50f51e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d2ce9634e5c9cb91a6ad4d69a8d9b1e1d8f01accd69b39606b4cd9b1ac3cda072cd335a6a6cd8d9b078f0f10d99b3639672c0d5ab3634766c0753cb34c3a750e9d47a03576c38e93cd1748e966c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b34d8d9b1ac6d8d966cb906b9b06b366b60ec1ad363566ac6e38e4f1c720d6cd6835ad36687606bc5c9d8b91d2cd0ecc3ad344d762ce9635a1d476620
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1abad1d6853a59a66cd8d9b0d6c760d6c6b986b63b03d1e87a20d78f0a6ad69c7274e391a0d69ab5a6b661d3b074ec3d061d35d3a334c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd8d9b60d6c6b60d69b3661ad35b03d1e87a2399c9cce46ce6367307670ece0eb475a036c78789db0e3b11d98b3a5872d3968e6731ccd8399c6ce1b38dc1b336366d8366c6b600d6c761d3874ec3a7069cce4d7236731b3983ac761d68f01cb36358d5a9ccd8d91b38e3c70d6c787880
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6ce371c3671b38366c6d8dc1b36366c0d69ad61d3b075b0f40d69ad1ad35a1b366366cc3b3876700e71c726e38f1c1db0e3a4f317486cd69ad0f19cc73361b638d9c3671ce00d9c6e1b8e1ad8f0d69c1d3a33d11ab535a6b4366cc6cd87670eb01cb39635a366ac7336364e71c6c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6bb1c749d2e91a3acc3ad31d0d72cd31d987523668
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7af47a1e261d6a1e8f419eb1d61d63ac19d3a3a7430f58ec3ac7833a7474e860eb475a0c3e8f4333e3c3c4cdd261d5b3075a3ad060fa2aeb475a1475d68f42833d98ecc3ac7583374e861ecc7661d63ac19ba74307ad1d68574e8a3d68eb0ae9d1418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x733636ad46b4e8d69ad06c399b1b63a746b4e8360d69ad35a35c9ae43a74758eb0361ad35a6b46b935c874e8ec7606c0f4e8ad1d5a1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x75a3d0f47a0ceb1d61d63ac18d5b34c761d98e86b5a63b30e91ac6ccdc63666cc399b1cd8e1b38d9c0d66cd86b35b06b4d6c39ad00f4599d63ac3ac760c74b3a58cd99b1b3361b38d9c359c1ce39c39d1e00d69d4ea3a4e9d18cd99b1ad36361b36399b06ccd8d9cb19cd0d6c6cce6075b0f43d1e806b4d9a66b635b0d69c35b1ad874ec0f4580ebc547a1e8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ba4cd8d9ad35a1ad35a35a6b41b0d99b1b56a35a6b46b4d68360d69ad35a39726b90ecc7661d63ac0d86b4d69ad1ae4d721e63c8eb1d606c0f4e8ad1e9d15a1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1f455d68eb428ebad1e850eb475a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d5d68eb43ad1e831ab5b1c727638f11b341af1e1e263cb36341af47a1e898d7638e93a5d230ea75a607a2c74e8e9d0cd8d69a9cb4d686b4d4d9b1cd81b0e9d1d3a19b1ab3563668d83b1d8758ec19b1b339359a3666cc6b360e6b1e1d68f039ba74074bb1336365b26b38d91e2f11cdd203b339875b075a3ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1d3a3a7433635a6b472d39686b935c8d66cc6b36606c3a7474e866c6b4d68e5a72d0d726b46b366359ac0d83ac758758eb066c6ccd98d99b30d99b8c6ccdc60d66cc6b3661d99b0ecd80db1ba740758eb0eb1d60cd8d99b31b33986ccdc63666cc1acd98d9ac3ad875a07374e803d63ac3ac760ce61ec787899cc1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d7a2cc3d0f47a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e8f43c4ceb475a1d68eb418ea74749d2e919b3639c39d1ce0d366b4d686c3672c6b46d58d59ab03966c66ba631b3369b40e74787a3d066b4d68eb1d60c72cd8d356a6b4d46cb939c606b33a6763b063666cd8d9a03a6b661d3a1d6a3d00d75a3ad0eb47a0c6b4cd666cc6b9c1ad8ec1ad98ecd835b1d81e8cf440
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x75e3c3c4c3d43d47a0cf4e8e9d0cd87666c1e9568eb36063cb39634751d989e59a63a3ac46cd1ab356a3668d8d9b1b0d6c6c6c6cd835a6a6b3636478bc47386b635b0db606ce58d398d9a6d80d6c6d33986b635b06b4d5acc3a6d803d1e87a26766c3ad83ad875b031d2cd8d3666c6b61b36386d3398d6c399b1d81d3b0e9c3a747a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c55d3a28eb50eb475a0ceb1d61d63ac18e9c749d3a3a466b4d68d6731b343b1e1e21ad34d59ab1cb396072cd3356a6cd351b0d6d3681e8cd3359b31b361acd70d9ac1e2c3666cb93671c8e5c9cb90356cd8ce71e0c75b1ad01d3b330e9d43a747a06ccdc63666e30db1ba46c6d8d5a9ad350e1b34d8e6cd87035a6d3361ad3666c1ad3599b0d69b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b8e37463719b8c374e869b1b635a6a6b4d68386e98d3636c6ad4d69ad07035a6cd69ad0e9748d86b4d9ad3a1b1b06cd69ad1d63b066c35a6b4e8ec760cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d666b3670d9b0d69ad873a0f160d69ae71c9ce318366b9ad1ce87a3d061d35e2cc0
  decide +kernel
