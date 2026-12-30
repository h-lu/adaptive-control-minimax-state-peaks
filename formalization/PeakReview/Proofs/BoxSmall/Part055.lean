module

public import PeakReview.Proofs.BoxSmall.Part054

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7408 leaves, numbered 427011 through 434418 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6f383c39e59b07a0dd8786ecd83c0d7662e93b1636687661d69a386e9672c6b0ea3b310
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d9c735a746b63a0e1b38e6ba4706b4d5a9ad35a1d8ec3b1e06e0d5a6cd58f163701f156a3ab583ad1d681ad35a35c9ae43ac7661d63ac035a6ce39b1c3671b3835a6b4d361ad3666c0eb61d6875a3d035a6b46b935a1d98ecc3ac758035a6b4d69ad1b3635b078f0f11ba7474e80d69ad33b18d36c0f63b0ec7833661ec7878f066cc0eb47a136731b3987663b30758eb086b4d69accd86b4d66c1ad3666cc35a6b607a3d09b398d730d9b31b3660eb1d6103ad1d684
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad36699abb1d8762635a66cb64d9c7239c678835b31ad9b1a0d69ab671c9ce391a1ad4f2cd8c0f45835a6ad69d9874e874eb30e9d06835a6ae9ae719e261d3b3075ac3d061d35d3a33d1303d14
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d68eb42
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b4d69b3c761374e886b4d9d8ec26e9d10766c3b3366066ce636730ecc7660c35a6b4d9bc1d8ec26e9d10d69ad35a3b1b360eb1d84dd3a20fc3e0cde861ec761e3b066e9d0c0ec75a136731b3987663b30763ac20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad3671b35a6b4763b0386ce371ad35a3cc7981c1ad36763b0ec7606e0d69b3cc798763b03701d68fb0ad43ad1d681ad35a35c9ae43ac758758eb00d69b38e6b4d68f31e6070d9c735a6b47635b03835a6cd8f31e61d8ec0dc1ad356a6b4d68763b0eb1d81b80f58eb0ad47b1e15a875a3ad035a6b46b935c8758eb0eb1d600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ad39c73c1e39c1e8b1cd8e9b39c7361e3c0366c798dc7370d9b83b87700369cdf0c1b4e9b3c77078f003ad1d7c2875a3ad00d69cf0e70e718cd9b31bc58d9b1b39c366d83b876c01acf61f063669b64e5b239ad8738768f401ad366ce3b87a1e3c035a6b397386e707a3c3d101d7a2a3d0f47a00d69bc3e0cd9b686d39be10770ed8186b4f19e266d39b3c50da6b671a0ed875b303c503ad1e84
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d3a3b1d83363969ad1cce4e6721b3371c3666ce0d66d8d8d86b3699b01b66b4d680e9d1e63cc19b1ad35a399c9cce43666cc6ccd986b3666c359b380db35a6b403b1d8763ac19cc6ccf18d99e30d9c6d9ad350e1b38dad87035a74ce9d0cd86b4d666c1ec761e266c3b336036ad46b4d68f31e601d8ec3ac7583398d99cc6cce61b38db1c3671b381ad359b0d69b360eb61d6c06d8d69ad1e4f200f5a3ad0eb475a0ce9d1d3a187ad1da1e8f0674e8e9d0c1d68fa2ae9d140
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d7a2cc3d0f47a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7a2cceb475a1d8eb418ea5d274b19ce339c78336c74b0d6c6b1b63566cb9035a66d361b339ad80f1e1e2674e8e9d0c6cd34d59ab1ce3939c7206ad66356b4d9a03a6bc6661d3a87a3d00d75a3ad0f47a0c6b4cd5b31db06b63b06b58f3435b1d81e8cf440
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x75e2cc3d0f47a0ceccd8759b07568eb418ecd8c74766275a63a3a46cc6cd58f19e30dc366b46e0da6c6e1b6370356a6ce391e2c6e9d1d21b4d68db35606cd8d36c399b680d6cc6b33566cb1b06b635ad306b4d72ce718c3a75a600f47a199d9b0eb60eb61d6c0c6cd34e69b1ae1b363c1b33635b0d6c76074f30e9d0e9d47300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7ad1d6875a3ad0674e8e9d0c3d68eb43ad1d6833a7474e860eb475a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d8ec2b4d99b8c6ccdc61b38db35a6b41c3671b66b4d68381e9d1d3a19b0d69ad35a3a743360f63b0eb1d60cd87b1d8758eb066c06b56a3a6b4798f300ec76166c6ccf18d99e30d9c6d9ad35a0e1b38db35a6b41c0d69ad35a3a743361ad35a6b474e869b07b1d8763b066c3d8ec3b1d8336036ad46b4d68f31e600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1d3a3b1d83363969cb473398e67306b39b1c359cd8e0d69ba743a7474e8361ad374e874e8e9d06c06d9ad35a03a74763b066c72d3968e6731cce60d66e386ccdc706b374c74e8e9d06c359b63a5d236036cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d675a3ad0eb476830ebad1e87a3d060eb475a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d8f42ceb475a1636c7b06d63c1b8f0e9c1e8b1b3b1e1f03674e8f60366e3c3c70dc787381b399c9cce473398e67300de1bc1e2c6d8e9d1d8ec0738e59d2c36c6b4d68d9b1b3600d66cc6ce7872738c371cce70d9ce0d9ce1b39c01f0cce9d1e8639c6cc6cda8d67386ce1b370e70035a7a2ccd66ce1b35c1d6c3ad061ad35cd639c3d1e0c1d75a3d0f47a0c3af16600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x78ec2bb475a14dc786e3d81cf0dc7a075a8e9d0f47a06d374e88ee4d86d9a6cd1b36366c035e3c26ce9d11b9c6e3c1cb9c0e7334e67236731cce600d9b1e636ce366e0e71b37006cd63b9c3781b367387339c1b370d9ce003db0ed83b87a0cecd8766c1d9b0ecd8186b4e9d1e87a3d066b366c359b360ecd875b0307c787899d68eb43b475a0c3cb33ad1d6875a3ad0600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8d9cc6ce61b398d9b036c37336364e71b1b381ba0d9b1b36366c366c73606e1b3659cb437039c770ec3b1d81ba7474e81b39c71b8e1ce3c371c0dab535a6b406d4db23b1e1e3c0dd3a3a740d9cb93c5c86d5a9ad3500f1e15d3a29ad8f0e9c3a761d383635a6b473398d9cc1b358e6c3ac7601e2b3a7458e59cb19ad35366c6cd83b1e1e3c01ad3a74749ce8c66b366359cc359b386cd9c0f47878f00d69accd9b1b386cd8e7078b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cd9ce3c3c780dd9a0e738d61da0e6bc587ad06e663b03a7661d3a1d3a30
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x79b0eb660ed1da0ceb361d99b075a3ab418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrlr
