module

public import PeakReview.Proofs.BoxExtended.Part007

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7606 leaves, numbered 61337 through 68942 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrllllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6d58e5a6b47339399c838e6ad4e5c9cb41c3b1ad35397272d071cd6ac383969cb473393c67307366b4d6838db5a6a18e6b5a6b41c6dab0c366b4d686d368d99b1b33606e1b635a6b46ce4d9c8386cd69ad0da6d1b3363666c0dc36d46b4d4d961c06dad35a06d4d8dd866e31b8cd986cd69a9ab0e36b470e6b471b30376072d3968f19cc78ce60db5a6a1c6e8c6da33661b35a6a369a6ccb0dc369ac70d69ac6e1ac0db5a6b40d5a9ab51b32cd6586e80
  decide +kernel

theorem pass_llllllrlrrrrllllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r pass_llllllrlrrrrllllrrl pass_llllllrlrrrrllllrrr

theorem pass_llllllrlrrrrllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r pass_llllllrlrrrrllllrl pass_llllllrlrrrrllllrr

theorem pass_llllllrlrrrrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l pass_llllllrlrrrrlllll pass_llllllrlrrrrllllr

theorem pass_llllllrlrrrrlllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e9d0d69a9b2e4d9720
  decide +kernel

theorem pass_llllllrlrrrrlllrlrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6acd58d72c370e670d9c6c68d59ac6b346d686b361b336235a6c6b4da1ad1ad89accd69ac3390d5a9cb4e51b2d353719b1ac83669ac6d360
  decide +kernel

theorem pass_llllllrlrrrrlllrlrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1da38e636713ac761b1b388d99cc6726ad62c366b4d472b536560
  decide +kernel

theorem pass_llllllrlrrrrlllrlrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68e5a72d0d99c9b2e46dab0cdc636d866cc0
  decide +kernel

theorem pass_llllllrlrrrrlllrlrllrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad8ce4e58d668d5a9ab1ab36583599b360d669ad35874359a6acd8d9a1d86b6688d59cb363668751d989d662c366726cce46e33663666c1b4d9a38d98e69c6c359a9b1ae1b36380e966c6b1ab3658e59b035b169d2c6cd1b2d353665c8d9969cb06ad9a0
  decide +kernel

theorem pass_llllllrlrrrrlllrlrllrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd96366b0dc399b0da6c6e1ad0d969acce472ce586d8d59ab06d339c1ad8d8e9b435b035a71ad35a1ad86b6386b4d8d9b2c6b5835cc35b361c0d69ad1cb4e5a1b2e4e5a37466cc6e33580e59ad8b46cd86cd58d9ab035b19c9b3638e91d2ce961ab53969a8d59b32d906d3369c0
  decide +kernel

theorem pass_llllllrlrrrrlllrlrllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l pass_llllllrlrrrrlllrlrllrrrll pass_llllllrlrrrrlllrlrllrrrlr

theorem pass_llllllrlrrrrlllrlrllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cd8ed8678c6da33986d9b50e3b1c36b61c7380db60e732d4e71c6c86e0d9ab51b336364e71c6b1b38c1bb06cd6c3c0d9c6d6c9b4370ec70db346e1ce0ece1dc1d3a1d636c3701b5a6b46b4d681ae719c9b2c36cd581b5363669c6b1ae26b638e436b4d4d69a8366b46d680
  decide +kernel

theorem pass_llllllrlrrrrlllrlrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r pass_llllllrlrrrrlllrlrllrrrl pass_llllllrlrrrrlllrlrllrrrr

theorem pass_llllllrlrrrrlllrlrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r pass_llllllrlrrrrlllrlrllrrl pass_llllllrlrrrrlllrlrllrrr

theorem pass_llllllrlrrrrlllrlrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r pass_llllllrlrrrrlllrlrllrl pass_llllllrlrrrrlllrlrllrr

theorem pass_llllllrlrrrrlllrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l pass_llllllrlrrrrlllrlrlll pass_llllllrlrrrrlllrlrllr

theorem pass_llllllrlrrrrlllrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b66b4d60ced8636b5619b8c3672e4e5a399c9cce41c6d9ab0e1ce56a72d350e39b4703733471b874cd8758cd8d9b06ccd6359b0d6c746c6ce1b338d83a71c9ae635b0d6c7036c6acd69ad03672c6b4736835966ccb46ce58735ab06ccd80e9ab53969ad03996a78e34d91acb366c5a1b6ac0dd19ac6cc9cd68e36636711ccd8cd64da71b61c6b48735ab506b4d8dc0
  decide +kernel

theorem pass_llllllrlrrrrlllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.l pass_llllllrlrrrrlllrlrll pass_llllllrlrrrrlllrlrlr

theorem pass_llllllrlrrrrlllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6d9ab50e3b18dab395a86770e0d6cb99a365cc8786e70e1b399a78cd1ccd3b19b0370db361c0
  decide +kernel

theorem pass_llllllrlrrrrlllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.r pass_llllllrlrrrrlllrlrl pass_llllllrlrrrrlllrlrr

theorem pass_llllllrlrrrrlllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l pass_llllllrlrrrrlllrll pass_llllllrlrrrrlllrlr

theorem pass_llllllrlrrrrlllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b35a6b43719c9b3391cd5a9ad35a0e36d8639ab35a6b41c6e8c0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x72d3968e67273390dd866cc6e33646d68ce39ad870db19c7368c0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d63b0ec760ce98d59b2c72ce58736c0d9e319cc6d3637035a6b2e4d69c72366c366b4d46cd81ad35a6c6d3680d9ad335b1a86cd73075a3ad03969cb46b366359b21b366366cc3ac7580d99b1c6b49b4cda6c3b0d6c46b62cdcc586b4d4e5a728d969a9b336359035a6731ad86b626b4d6c35a46ce8e4e61ad35359c9ab43669a9d6306b4d8d6ac6b40ecae994755aa16758eb0a6ad66c3a3a4ea58ea59a3719ac6cc9acd8d91ab38d93981e8cb3ac7614d666ad3580
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6db0cdb18db619b8c374e89c6d9b0e1cd938dac7035c9ae4763a19b1ad35356a3671c6c9cc36cd81ad35a3a63363669b346da07659b1b273643acd39a036c72e4e5a3c9e40f19cc6ccd8763398e6706b4d68db0d6c366c70d99b471d21cd69ad1cb4e5036d866cc6d8cd9873538d9c3671b06acd8cd8d66c3666c70f6186d8e5a72d1e4e81acb3658e59a39ab3540
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cb4d68e67273390e6b4d68e9d071b66ac386d5a9d30e36d1c1b35a6b43b1d8758eb037436ad472d353666c6c86e0d9ad35a1d33b1e06e1b635b0e036cd69ad035a6b472e4e5a1b6336636663a6b471b386ce3606dab035a6b47339399c86d68e3663671b0dab1b361b8738e1b3638d606d6b4d681ab3958d966cb0dd80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r pass_llllllrlrrrrlllrrrllllrrl pass_llllllrlrrrrlllrrrllllrrr

theorem pass_llllllrlrrrrlllrrrllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r pass_llllllrlrrrrlllrrrllllrl pass_llllllrlrrrrlllrrrllllrr

theorem pass_llllllrlrrrrlllrrrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l pass_llllllrlrrrrlllrrrlllll pass_llllllrlrrrrlllrrrllllr

theorem pass_llllllrlrrrrlllrrrlllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7339399c8db56a19b8c6dab50cdc60eb466c6ce1d68ce35c1ad35a397272e439726b358d66b03635a6b4d68759c6b306c35a6b472e4e5c872e4d66b1acd606c6b35a6b43accd660d80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b2e4d6c71c8e59d2c36ad46ace56a0d99cd835a6c74da1ad83b1669a9b4b693cb919b31ae61e5c8cd98d730365b261acdd2e91b06b3a5d27972336635b0f2e46731ad81a8d9e9748c0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8d5a9ccd3643635c9ae46ccdc63666e307670ece0eb475a073a7474e80e9ad1b1ae4d68d99b8c6cce60ece1d9c1d68eb40e6ce9d00d5a9adc3b0d6f07607333936c71b6381acd635a6b43671b386eb35838d9c3759ac1c6ce01acdb270d66d9383ac75836366b4d687671b3806b5bb0761add83b035b638db1c0d66b1ad35a1b38d9c3759ac1c6ce1bacd60e36700d66d9386b369c1d63ac19b35a6b43b38d9c00
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r pass_llllllrlrrrrlllrrrlllrrl pass_llllllrlrrrrlllrrrlllrrr

theorem pass_llllllrlrrrrlllrrrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r pass_llllllrlrrrrlllrrrlllrl pass_llllllrlrrrrlllrrrlllrr

theorem pass_llllllrlrrrrlllrrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l pass_llllllrlrrrrlllrrrllll pass_llllllrlrrrrlllrrrlllr

theorem pass_llllllrlrrrrlllrrrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cb4e5a399c9cce439ad866e31b6c337186b5a338e6ad4e9d070dad19c735674e8380
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7d8cad47656a15d3a28f568f42ba7450aeb1d61635a6a73586b61ab6386ad4e3a46b533a4d872d3968d69ad0d66b1acd876306b34d4d59b1b341d2cd358d59ab1b2cd8356cd06caec65356b358356ca741b2bc6536b34356ca70f461b8cd98dc66cc359b631acd9836569b358e1aacd9c1d5a3ad00
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b633718db19b30d66db0c6b36d860d95a6cd5a8d69ad1d30e1b2b4db1ab361c1e995a3b2b40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d9678cb0ead960aecb361d967053acd19d274b1acd1b358e3670d9c6c3569ac6b4e0d69b4761ad8e1e303d465759c3b3829acd3597272c72cd03aaf1947aa0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x766c66cd8c3accd660aecc76614d5b347476274b1d4b3472d3968d99b1b2359b1acc78c0f587a15d98eb0a6cd34d5a9b2c72cd80
  decide +kernel
