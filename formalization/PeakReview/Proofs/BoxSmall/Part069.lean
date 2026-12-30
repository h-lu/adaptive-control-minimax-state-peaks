module

public import PeakReview.Proofs.BoxSmall.Part068

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7381 leaves, numbered 534504 through 541884 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e3c3e0cd6c6b61d8ec18d9b1cd8e9b7386f00e6c74d9cf0e7839c738036c73cc1b639af1e1806ad68d973360d9b1b5a6b91b36366c0e1b36366b935c8d9cc6ce60706cd8d9cd8d9b0ec7606dd3a0366c6cd9cc6cd8763b036e90039b1cdc1e3c19ae635cc3b1e60c72f1c39788d9b31cd9ce33c41ad98d6cd8d41b639b3435a9d9b180e5a72d1ccd8e6730733639ad35a35b1ad81c3671cd9b0e0d66c736366c761d8f036c1acd8d9b1e2f11b800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l pass_llrlllllrrrlrllrllrrrrlllrlllllrrll pass_llrlllllrrrlrllrllrrrrlllrlllllrrlr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cec3c3b1d86e0e761e1d3b0dd80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r pass_llrlllllrrrlrllrllrrrrlllrlllllrrl pass_llrlllllrrrlrllrllrrrrlllrlllllrrr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r pass_llrlllllrrrlrllrllrrrrlllrlllllrl pass_llrlllllrrrlrllrllrrrrlllrlllllrr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l pass_llrlllllrrrlrllrllrrrrlllrllllll pass_llrlllllrrrlrllrllrrrrlllrlllllr

theorem pass_llrlllllrrrlrllrllrrrrlllrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b5356a36b4d68e5a72d071b566ad68386d69ad1cb4e5a0e36cd69ad0706ce6731cce61d8e398ed871e303760dad3968e66c733607836c73398e6730db61c78c6db0e3c606e1ce5a72e473398f19cc0f00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b363b361ce71c7638dc1cf0f0ec761b80763cb9397207c5ec3872f470367638e70f361c76383ce1db073c1d9b90db6a0ec7803ce1b9c738e1e38dc70079c366ec3c3a79c1bc0dd87873b383d803a7726e40f2f13788733b1d9b641cec1dc9b436ad4d5ad03b1dc076372d9397380ddc0ece1b671b361ce366c0763b360076378e371e0f16ec3800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrllrrrrlllrllllrll pass_llrlllllrrrlrllrllrrrrlllrllllrlr

theorem pass_llrlllllrrrlrllrllrrrrlllrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb4e5a399cc733983671cd69ad1ae4d720e1b38e6b4d68d726b90706ccd8d9b51b398d9cc366cc6cd981b60dd3a19b1b356b436731b3986b366359b303700
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e38dc783c5b8f0367c331b9c73c1ce39e039b1ce39c366c7638367386d3a6d801b33b1d878ec18d9b8dd0db1cf3036786ce7406d93972366c6e70e1b3636d68f1cd81c1ad36c6d835a6f1d878f036e9d0006cd98db9c3e06cd8d9cd86d39b606cdc3673600d9e3c3c7831b39e1cdc1ce39b80e5c9cb986d3a6d835a6f86374e8e9d00da7361b4d9b000
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrllrrrrlllrllllrrl pass_llrlllllrrrlrllrllrrrrlllrllllrrr

theorem pass_llrlllllrrrlrllrllrrrrlllrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r pass_llrlllllrrrlrllrllrrrrlllrllllrl pass_llrlllllrrrlrllrllrrrrlllrllllrr

theorem pass_llrlllllrrrlrllrllrrrrlllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l pass_llrlllllrrrlrllrllrrrrlllrlllll pass_llrlllllrrrlrllrllrrrrlllrllllr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e4e5c8d9cf0dc3786e0f1d86e1e3b60dc0735a6b472e4e5c81e5c9cbc436ad4d5ad01b371e1b8e1cdb0f0ec7036b4d68e5a72d0372ce586d59ab01b39dc1e1d8ecd8376073b383d83a7672e41ec03673398e6730eb61c7631b6ad438ec603cbc4e5c86e5a72d1ccd8e66c039c6db43c3b1c36d68787621b6399cc733986db0e398db1c7301b668e6ad4e671b200db1cce4e67236d8678c6e8cf180
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b35a6b4366731b33986d8e36d5a870dc71b6ad4380
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cdc371ce0e6e1b3703ad1d5a1d68eb40d69ad1ad35a1d63ac3ac7580e5b8e1cbc70733c58e71d8ec3b1d80dad1cd96a6cb90366c66d8ec586ccd9ad80d66cf1e11b6366ce393671c81b336668d5b3966c01ab35a6b436678c6ccf186d38db35a6a1c369c6d9ab0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ce39e0e71ce0ed1d68768ed035a6b46b4d68758eb0eb1d603726e4763763b0f1d80f386d96c9cb6700d78f0c6cec761d8ec079726c37334e668e66c733600e6f1e11d8dce3670e5ce01b4d9d8ec23b361cd9b1b8d86cf0d9e001b5356a3666e31b337186d38dab535a6b41c369c6d9ad35a0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.l pass_llrlllllrrrlrllrllrrrrlllrlllrlrrlll pass_llrlllllrrrlrllrllrrrrlllrlllrlrrllr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ce366c39c6cd83b361b366c1d9b0ecd80db1e4d723cc7980d9b1b36d839db0366db06cdd80de33e06e9ad1d3a075c36d4da81b3738e7039ad35a35a6b40f9721b56a6ad401ce5a72d1cce6399cc0399b1cce61b39c399ce06b4d9b0d69b360f3361e66c06d8d726b4798f301cb64e5b2366db06b706cdd0db06cf8c39ad3635a6b40dd1b66ac0ec71b674c1ccdb4039cb4e5a399cc733900
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l pass_llrlllllrrrlrllrllrrrrlllrlllrlrrll pass_llrlllllrrrlrllrllrrrrlllrlllrlrrlr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ce363c71ce0e71e1d8e39c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r pass_llrlllllrrrlrllrllrrrrlllrlllrlrrl pass_llrlllllrrrlrllrllrrrrlllrlllrlrrr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r pass_llrlllllrrrlrllrllrrrrlllrlllrlrl pass_llrlllllrrrlrllrllrrrrlllrlllrlrr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l pass_llrlllllrrrlrllrllrrrrlllrlllrll pass_llrlllllrrrlrllrllrrrrlllrlllrlr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd8eb93721b56b46b4e5a0763cd81bc71ce3878e378780dad35a3969cb903b361b6a6d407726e437336399b0e71c738e700ec766e40de2dd8783c5ec381b399cc78ce61d8e39c3b871cc079c36cb64d9733800db1cce4e67236d8678c6db0cf180
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd69ad0d99e31b33c61b638db35a6b41c36c71b66b4d4380
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cb9c70f1c6e3839c770f383b1d81b8e9e4763b01b39c7873a3706e3c39c6f00e72e4e5c8e6731cce601b93723cd8766c1e6c3cd80db1e4f23cc7980dc78ec39d83c6db073b039b61cec1d8de8f40ec79b007397272d1cce6399cc01b3c761f039c763b0f6035b8f0dc7b039c6e3d01b399e31ccec61ce3a70d9c7638037271d8ed0ec7606d68e9ad0ec758763ac06ce6d86ee0736c3b1d9b901b8de60e6d1d3b93600e6c6ccf18d99e30d9c7670e1b4e36ad4da87000
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r.r pass_llrlllllrrrlrllrllrrrrlllrlllrrrl pass_llrlllllrrrlrllrllrrrrlllrlllrrrr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r pass_llrlllllrrrlrllrllrrrrlllrlllrrl pass_llrlllllrrrlrllrllrrrrlllrlllrrr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r pass_llrlllllrrrlrllrllrrrrlllrlllrl pass_llrlllllrrrlrllrllrrrrlllrlllrr

theorem pass_llrlllllrrrlrllrllrrrrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l pass_llrlllllrrrlrllrllrrrrlllrllll pass_llrlllllrrrlrllrllrrrrlllrlllr

theorem pass_llrlllllrrrlrllrllrrrrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ce38f1c6e0e7878763b0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l pass_llrlllllrrrlrllrllrrrrlllrlll pass_llrlllllrrrlrllrllrrrrlllrllr

theorem pass_llrlllllrrrlrllrllrrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e4dc8ec7339be1873b381cd9e3c3c780e797272f101ce8de7039be1874f2e4dc801d8de8e3761e0f16ec3c01acdc9b91b3671e3c3e1e039b39678f0f1c03672e70e5c8d7a3d01b99ba71c80e6cf1d878f01e378e371e0e71b8e01b37271e3d0f10e6cf1c749cba400f46cddb07c1b743c1cecd83d83b5870074d9b8dd839b1cece0371b86e39d803b1bc5ec3878bd8700d9b93639b1d372e70dce01ad98e6ce59a06d8e7660db1b668075a366ece0f0f61c3761e1e3800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l pass_llrlllllrrrlrllrllrrrrlllrll pass_llrlllllrrrlrllrllrrrrlllrlr

theorem pass_llrlllllrrrlrllrllrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x78e3c7b03c71e3c0e9adce1c768ed0ec768074f3c3c7839c73c0eb51fc2c1e8f401d35ccf843a7c73878f07a3d080db1c76386d8e3b8706d370ee1dc0db1b8766e436da806b4d9ce1ce39c1b370d9ce075a3ab43ad1d681ad35a35a6b43b1d8758eb00d69ce39c39c7638367386ce703e3b0ad1ec76166c1d68eb40d69ad1ad35a1d8f30eb1d600d69cdc366e0ee1dc0f6135c9ae4798f307b086b4d9ce1b39b076c3cd81d68eb426b935c8ecc7660eb1d6100
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrllrrrrlllrl pass_llrlllllrrrlrllrllrrrrlllrr

theorem pass_llrlllllrrrlrllrllrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l pass_llrlllllrrrlrllrllrrrrllll pass_llrlllllrrrlrllrllrrrrlllr
