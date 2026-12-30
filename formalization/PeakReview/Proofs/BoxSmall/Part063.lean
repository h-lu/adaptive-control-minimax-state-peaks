module

public import PeakReview.Proofs.BoxSmall.Part062

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7591 leaves, numbered 488216 through 495806 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b2d9c39c6e3835a6f1d878f036e9d01ad36763cc3b1d81b74e806b4df0c6e9d1d3a035a6cf1d878f039d3a3a7400db1ae4d7236731b3980e6c797272e436cd5a83b1dc0db38e670dc71ce381b6ad41d9b0ed80f2e4dc86d5ad1b34d9a0763cd81bc71b8f0738dc780dad35a399a72e40ee4d86da9ab50073969cb473398e67300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b5365b23671b56b46b4d68386d38dad35a35a6b41c1b3636b635a3b1b3606c366c6cd69ae46cd8d9cc0d80dad35a35a6b40d9e6c38f1c36cd5a871d8e0ecdc87876386d5a9b2e66c0e3b8701b66b4d680d5ad1ccd399a1b4e36b4d68d69ad070da71b56a6b4d6838399b1b35c9ae46ce636730361ccd8db1ae4d7236731b3981c06d69ad1ad35a06cd8db35a6b41c76c386d9ad350e36d1c1b969cb47336399c838ecda870e72d35a399a73341c6d9ab0e036cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78b33ad1d6875a3ad0639672c673336786e3741cf0d9b81e8f43d10d672f13788eb31749d4ba40d666d8dd0da760e7874ec0d86bc59cb1ad0359ce39e0f1e0d1b3726e474b3606b9e1ce1e3c18f2cd8d603a75874e87a3d00d75a3d0f47a0c6ccd74e8e93a718c759876698e86b598ecc3a91ac0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e8b3366ccecd986b4d6c1d6c3ad8186b4d74d6c3a743d1e83075d68f43d1e830ebd1660635a66ccd9b36877076c3a1ab5a68ed0ecc741d3a3a4e960f2cd8d60d762e4ec58d987660d99ad9a63cc3b31c3acc751d235875a6c1e9674b1a3a0e9d1d274e8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1af47a1e898d74b3a5d230d6b1d69836a6e966c61d3acc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b93634dd1bb0737c30e7726e406e3d0db1bcc06b4d73c39c3c7830e9af46660ebc5987a03669e2f61c397a23cb396358751d989d9a63a3b3103966c673678f0c39b9672c0d9ccd1d9ad036d1bcb341ad98ecd03a751e87a3d01af61c7278b91d2cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e4dc8e8e6d9c1bb81cdce39c3c6cd80e766c073f0c379c0e9bc7361e3c074ee4dc806bc78763c18d738e70db1b86d8f03e8835e3c3c7831ae5c9d8f0e9c1835a6b3371b86d8f06cdc3a781e8b06b4d5d3b0e93a746300d9c78b761e0f17b0e0d72cf1c723a1e61da63a1af17278b1b343b30eb4d103672c71b39ce39366c6cd80e6d9cb0366cd9e306db40e9b39b1ce1d8f01cdcb397206b371e33c436d680d6cc6b5cb186d3cc1d3cb34c3a75806cf871e27b0e3c4798b3a580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x74ba4e9638
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8f43d1e833e3c3e0cf361d9b0768ed061f1e1e26766c3b3660ecd875ac0c1d99d8ed0f60c3aced1d68768f41818
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d9c39c6ce74369cdf0c0e6e1b39d00ec6f61c6f383c1e8b798780373c39c3c61bc4dc8e6c74d9ce39b83c7806cd639ce39b873a1e3c01b4e6f860da73678b007668d9d8f2f137883760e6f17278b07b039dc9b907b06dcb3960f400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e5ce1b9c0e71cd8e9e5ce1b903a6f1d84798db38d9c39c6cf0036c73cc1cd8e9b9c73c1e39c003ce1add87873b93720f607b0e39d9b07b00366e3c3c7839e1ce072f139788df09b3b1d8479726e436738e70e71ce0dc6e1ce39c01af14e71d8ec2372e4e586e39c7386ce39c1ce39c35b1b801b358f31b366e1b8e7073c366e00d9b31b6639b1b8e70db1b8366e1cec001d9b0d9d8dcb670e5b8e0379c0ec6d9c726e38e41bad03b1f178e1cbc701bcc1d3678e3c4f1c720f5800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6e70ec3b1d0db39672c1e1d9b0e83a74749d698ba436b561c6d8c6da38d987356a7334d438db470e6cd5871b8e072cd9c723cb0e6cd69a83699b68372c71cd6ac1ccdb03671c6e386cd8e3b1c1d8e3b13b1d1d886cd69ad0e5a6b46cce4d99a06ce58d68dab1b356072ce58e59b0d9ab51ab5365a83666cda00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccd8ec66c366c73360d5a6acd8d36c1ad3666c0eb61ec1d68f40d69ad1ae4d721e63c8eb1d603671b386ce386cd8db435b0d9b8781e63b0ec70d6cc761d8e81ad35a3969ad0e5c9cb46ccd98d99b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b9c33635acd87c781b0f266c6d68e360d69ad35a35cc6b43c7878f036c1ad35a6a6b4d478bc46d80eb61d6c1d68eb40d69ad1ae4d721e63cc3ac7580ec761b1cce1d38d8d9c1ab356a39c726b38e436d5a8366b46da0d6c6ce586db06d3701adb18d730d7631d83699ad33a6361ccd6c6b606cd698d6cd806b4d68e5a72d0d99c9cce46ccd98d99b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6b363670d9c6ce1b38d9c0f19e8f40d9ad35a1ad35a3a740e71ce1b38dc35c6c1aec7474e06d8d5a9ad35a03671ce1b38d9c35c6b81b9d1ce81ad5a8d69ad1ad35a072e4dc71b8e0f4b90db1ab4d69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6d69ad1cb4e5a0e36ad35a6b41c36b358e5a72d071b66b4d43836ad473398e6730dc71b8c6e337181b686d8e5c9cb91e3398e67303c1b56a399cc73391b33c636678c0dc369cb4d68e66c73360780
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6cd72e706bb1c7380dd8f2c0d6e6723ce3906e9c0dc7961cce366c371c738d837386d86d8ec1d3366ad6878f0ec760366e3966ce39c0399b35a6a3c5e3c06cda6b96006cd9b91d8f0ec70d9cdb0761dc38079638d9b1b38738e70e71ce0763b0ec760d9ad8d86b9b41b369c3b80399cb939723972762e403e58c7987a63a1ae9d874e86b4d6ce7473830e9b6981c35d38e4f4e1d1d88f4b035d3a3a70e9e61d3a0c766c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ce38d9c3671ce0da6b61b86cd8736370d6c0d731d8798ec1d3366c6ce5835ce0d6cd8760356a6b4d6872d3968d99b31b33980d97278e391cb93b161ad5a8d69a9cb4d40
  decide +kernel
