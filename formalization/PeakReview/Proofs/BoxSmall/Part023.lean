module

public import PeakReview.Proofs.BoxSmall.Part022

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7778 leaves, numbered 177037 through 184814 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x78e3c4f1c72358d9ce3c3c472f1c39738369b3678f086b4d9ce3c5079b0eb6601e59b0e71d8d9b8f0dc7839e1cf00e766c0e6ce71c9cb076b03a6e71ce1e3c06ecd81cd9b343d801b38d371e1ce3781b8f0dc7b01ad3578f0f1e0c3a6b5a60ebc78661d6a035b1cbc4dc8d6cd8d687661d989d9b1a3a3b3101ad397385db0ed823a9cb9bc661bb06d9a3c10e59cf0dc782eb51e846cdc97998e8ea481ad356bd1663ad30e9d0e9d661d3a0d0da6ba59b1835a6ba751961d3ab00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x763d0f1e0cecf1e1f061d99d8ec3c760c1d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4e71966d39b3c7878f00d69b37271e2c0bd1e8435a6ad69ae71c9cb1874ecd305a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad367874e1cf0e466cf1e198dcb361b936369cdf0c1b4e6cf1606ce74369b600d678ee0f1e0c6cd63c5e3872f1c1ad63738c3a75a60e9b661d3a80366cc7639c6cdc39b60ee1d806cf86636672e4e5c8e9d1e87a3d003af47a1e89875a875a3d00d69d2cd3366770ed83b1d831b33761e1ba3c1b8f0f1c1d3a33d181aed1e87a3d0635d8ba4ec5d23581af1e1e3c18d99e38f1c39c73835835e2cc6b9672c607a3d0f440
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1d8d9cdc366e0f1dc03b1bc5bb0e1e2f1c0378e70f81b93723673686d39be10770f3601d9c3673b383d83b1e5ce1cb9c06f303761e1cee4e0dd800e6bc78474f2f1c21b4e5dc3b823c9adc7873b0f6040
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78b71c3978e0e9d467a30
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78ee0f1e0cf358766cc1da3b418
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad63b30e9d0b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e5e24e71d8dce371e0e71cf00e7726c0ee4e1b371ba1b639e606e3c371ce80763e2f61c397a38023a6f61c6f383c10dec38f1c26e4dc8dcb9c397381b3639b1d36e70de01b363b1b9c6cd8738e7006d8e7e10e6c735e39c201e70d9bce0f0e9d9b907b03747873b923d006ce71c9ce30e5e3872f11b363ac6cd9cc6cd86cdc39c0366cc6cd9ce339c6039b1cd73639c21ad63672f1403ad1cce6e59cb907b06dad0f07372e48f43b51c011d93673b93720f60db9672c1e820db26c6d9936a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7a38f470e5c8ea5d24
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6e39d0db1ce83c783d14d9e3c3e0c6ce71cdc13978e1cb9c1b4e6b0da6cd9821acf1d878f0639c6cdc39b609b8f0dc7b0371e1b8f40d69b3c7387c186b4d99cd8e6e0f1dc0c1076ca3ab9c73c19075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x75a3ad0aeb475a14
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrlll pass_llrlllllrrrlrllrllllrrlrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7d15356b653b30ea4a3e9650a
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrl pass_llrlllllrrrlrllrllllrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r pass_llrlllllrrrlrllrllllrrlrl pass_llrlllllrrrlrllrllllrrlrr

theorem pass_llrlllllrrrlrllrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l pass_llrlllllrrrlrllrllllrrll pass_llrlllllrrrlrllrllllrrlr

theorem pass_llrlllllrrrlrllrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6a
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrllllrrl pass_llrlllllrrrlrllrllllrrr

theorem pass_llrlllllrrrlrllrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r pass_llrlllllrrrlrllrllllrl pass_llrlllllrrrlrllrllllrr

theorem pass_llrlllllrrrlrllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l pass_llrlllllrrrlrllrlllll pass_llrlllllrrrlrllrllllr

theorem pass_llrlllllrrrlrllrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b3638e66b9c38ec4db361c748e9674b06d661ad69a26cceb4d1749d662c74b343b30eb311e98ce93a960
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7a3d0f44
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1abad1d6853a59d2c674e8cf44cd66b361acd9c1ad35b0e9ad81e8a3599b38e3935b1c723a59d2c0d5ce39c39d18c75a6c0d5d6c3d0eb47a0c6ccd6c71d27663a3a46b06bd1663ad303a747a1e8835e8a9b335aa74749d38c60
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7a2f47a0cfc4cd69ad1e63a1a1d6cd8e9d0c1f47a15d63ac28eaec7450635d2e919e58cd66c7334e5a1cb39c7380d6b3563cb0366b35a6a372c1ad9c0ec74749d3b0e919b3366366730d99b386b3660d66b8735875a3c06b4e3659ccb91b2cec5c81d2cd3359b1b26b36391e2c35ad35a03a7474e86b535cb34c3a7500d9d72cc3ad83ad47a0c74cd6d38761d89ad698e8ec474b340
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrlrlrl pass_llrlllllrrrlrllrlllrlrlrr

theorem pass_llrlllllrrrlrllrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrlrll pass_llrlllllrrrlrllrlllrlrlr

theorem pass_llrlllllrrrlrllrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6cc
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrlrl pass_llrlllllrrrlrllrlllrlrr

theorem pass_llrlllllrrrlrllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrll pass_llrlllllrrrlrllrlllrlr

theorem pass_llrlllllrrrlrllrlllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ae96763a3a7418fa58c3ba5d231e60e66bd1e87a2635d2ce9630ea7660e9d99874e8346ba59d2c6b41ae96698ecc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x74b3a58d68e9674b1ad1cd8e3670d9c70d9b46e1ad86cd8e0d9a6d8761d8e1b3369b43b0ec41ab9672c6cd06ccd969e38e472ce960ecc1d2cd8d635a6b1cd6c1ad86cdc3b06b4d8d9ab1ab365835ce0d6cda1d81ad6c6b43b0f3135cb39635a1d1d98835cb3a58d6835762e4ec58d66876606b3b361d1d27698ba474b343b30eb4d135d52ce9631d9876620d99e62ce9635a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd8d8d69a6cb935c71c8e5c9d8b906da6c1ad6c6b43a1ad335b1c726b638ec4762cec583ad360d6b36358741ae59b1ac3a3a93ad361d1d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad33599ad3b0d69c35a761d383c51e59cb1ad06b9726c63b306ba747a1e898eb4d0ea741e8cc35d2ce9635a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b33572e4f1c7239674b07661d69b0c6bb172762c6cd0ecc3ad311d69a2e93b3160
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad35d3b0e93d18c3a7543ad47a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d3acc3a743d1e8335a6b370d9c3a6b473834d9ad35a1d2c1ad39678c66b5a6306b4e747a1e899ad35a3ac760c35a6ae99d8981e8f423a59b1ac72ce58d68dab1ab3560d67360d99b4da1d839674b1a6ad4e669a8d972738c1ada6d06ccd6c6b43b035acc766874e8753acc3a40d666b4d59b30e9ad83a6b661d35a0d1ab5b1d1d89d9a3a3a474b340
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6bad1ce87a3c18d72e4f1635835e2cc75a60d78ac7a59d2c61d3b303d14e9ad1d3a19b1ab535a6a356a6cd8c361d3a3a4cd8d9b1ad1b074e8ec760cd8d669b26b36359c1ce33c781cdd20e9666c6acd9634e701d99cc3ad83ad1d680ecc59d2c6b46d368d8d9c366c6b835b1ad86db06cd86cd8db0ec0d699d346b61ae63b06acd9a63b835ac7403a74749d2c66ccd8d9a6c366c6cd835b1b4cd86b6366c0eb47a1e886b3366c71c9ad8e3b11d8b93a580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrllrlrrlllrrlrl pass_llrlllllrrrlrllrlllrrllrlrrlllrrlrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrlllrrll pass_llrlllllrrrlrllrlllrrllrlrrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7598e8e93a5d234
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlllrrl pass_llrlllllrrrlrllrlllrrllrlrrlllrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrllrlrrlllrl pass_llrlllllrrrlrllrlllrrllrlrrlllrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrllrlrrllll pass_llrlllllrrrlrllrlllrrllrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x74b3633a59d8b1d1ad353969a8d669b26b38d906ad69ad06b335b1b360ec1d2cd8cd99b1b26ce36359c1ce3939c60d6b635a0d5b2ce58d61d981ad7898ed30e9d0e9d9874835d8b3b1635a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad38d699ad8d9b0761ad9b0e86ccd59b2c72ce583b360ed368741ad72c70e8ecc4f2cd358747520
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b9d1ce1d6c3ad818d738e4d6c761ad8e0f4e3035ce39c3ad1e0c6b9672e47035d68f43d1e0c6b335b1d876386b63b0e9c1e8b06bc598d74b3a58c0
  decide +kernel
