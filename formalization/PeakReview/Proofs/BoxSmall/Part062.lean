module

public import PeakReview.Proofs.BoxSmall.Part061

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7809 leaves, numbered 480407 through 488215 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d6c3d0f47a0cecc758758eb063b1c762762e91ac6cce4e668d99b31b3360d66cc6cd86b35b0e700f47866758eb0eb1d831b34d35a6a6ccd8d91ce3939c603d159d63ac2c74ba4e9633671b386ce36706cd8d9b0d6c6b60735a39d0f47a01aec787c18d699ace3670d69c74e0f1980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x73638e6b470e671b8e0d666c6cd9b0db606ccd8db1b80d69accd6986b4d6cc1ad35b30e9ad80d69ad1ad35a1acd98d66cc359b31acd980d9c6c6e386cf0f0d71c1ad9b0ec3b1c3b4d87479886acd69ad0d99cc6cce61b633663666cc03671b386ce3706cd8d9b0d6c781d3b0e9d0e9d1e81ad35a35a6b4359b31acd986b366359b301cb93c71c8e9674b0d9ad351b334d9a3666c6cce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8ce6399cc36c71b6386d38d9c0d66c6d36361b36399b06cd8d6c6730d6c6cce6036c6b4d68d726b90399a6c9b33636706cd8e3b1c35b8761d8e0735a6b472d39680e6731ccd86ce398d9c6c1ad8d6c35b1d835b1ad874ec06d8d69ad1ae4d7206cb3658e5c9e2c39ab53969a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3b31b3661d98ecc19b30d69b366366cc3b31d983e1367a20f58eb0eb475a0ce9d1d3a187ac75875a3ad0674e8e9d0c0cd9b31b3661d98ecc18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b3398d99cc36c71b6c31b638db6183671d366b4d68386ce39ba741c1ab4d5a9ad35a1d3a3a741b0d5a6ad4d69ad0e9ad1d3a0d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x763ad0aec75853d166758d9ac3ac75831ad33671b26ce38d91ce3939c606aec7878f0635b39636681aeb1e1e8f063666b638e70d69c74e0f19835e3c331ae59cb1a07a3d0f447336369b35a6a1c399b1cd9b0e0e9d1d3a19b1ab535a6b435a746b63b0361d2e9336356a6ad46cf11b03b3361d9b0759b0eb600f47a15d63ac29ad663b4d0eb1d0da9d69874e83d16399b1cd8e1cce399c1b33635b1b1b0d9b1b336075b0d9ad83ad875a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x756a3b360eb475a0ceb1d98758eb0639674e39c19b35a6b439c74e81b96336c6cd581ae5c8cd9ab51b0e66d3681d3b0e70e7478335a6b46b4d68762f10d9a6c6acd5a8d966cb9036699ad335a74361b335b1ad8074f630e9e60e9ad661d3a81b3366366730d99b8c6ccdc60d66ce1acd9c1acdd266c359b33600eb61d6c1d68eb419d98ecc3ac75831d335b1a35b835b31d8356cd31d9b06b663b03a761d27a30d99c9b3391b33718d99b306b3670d66ce0d66cd86b366c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ce9d1d3a0e36b4d4d9a6c870e74ba471cd59ab0e0d7b09b1cd9b1b386cdc367036d81b34d8d9b2e4e71c86db00d69b3639c39c73834e99ad35a1d2c1ad39c67899b3a63607c787899d3a3b1d830eb3a74763c180d69ad1ae4d686b366359b30ecc76603ad871ce1b638e706d9cb0dc3b1c36d1b87381cb3963668d9ab51ab5365b20d99b36835a69ad8d6c1d83966c69ad35399b1b23671c9ce39c06b5a6b606ccd9b2c6cd83b3601ab535a6b43666cc6cce61b6c38dd18db61c6e300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ab535a6b43666cc6ccd987374c38db618db61c6db0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d8e39c39c6c3b1c738738f035b1d86b63b06b63b0e9d80d59ad35a1ae4d68d99b31b336603972738e472ce961b56a356a72d35039c71c9ae38f1c1d38e4e97486cd69ad0d69ad1acd8d66c06cd8d636c6cd580e71b87363c1cd8dd836c781d3cc3a743a747a072e4e5a399cc73398359b31acd986b3670d66ce01e2e4f172366c35a6a72d35a1b3363670d9c6c6ce3806b63c3c4ec71d88d9a3969cb473398e66c1acd98d9b0d66b86cd80d69b1ab3563659cb900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1d8e39c3ce1c78e0ee1e1ce1d9b90f0ec780
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b638ecdb21c374e8e9d071b56a6cb66838366c6dc9b9c0db606cd8db38d9b0e71b3606db00d69b3670d66ce0ecd86cd9b03ad1e84e9d1d35a1d3a21ad359b386cd706b35b0e6b6078a74e8d69ad0e9d107cd875b0763b419d3a3b1d830f5b0ed0f47a0ce9d1d8ec180d69ad1ae4d721acd98d66cc3b31d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8cf18dc6730dba741c6d9ab50e1b74e838db61c0e9d1d3a19b1ab535a6a39c678f037074b336366ac6b1b81e8ad366c6ce1b36367078f0f11b37483569b2ce58d39b00db1ad35a35cc6b980e6731ccd1d8ce63667306b4d6c370d9b0d9b1b86b60d9cb1b361cd9ab07336c1b3639b435b01cd69ad1cb939680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cce6399cc3b1c731d8e39835a6a72d35a1b3398d99b1b3381b86b6366c361ab3563966cb90dc366c6c1ccd399a399cc73360d9c6b86ce386cd8d6c35b1c0e6cd69ad0366cb1cb3961b6ad40d96c9b38d91b38e4ec71c87366b4d41b4d68db40369ad35a397272e40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8cf18dc678c36c71e6c386dd3a0e36cd5a8703a7474e866c6b4d68e67272e4366b1b361d98eb037074e8e9d0cd8d69ad1cb935a1cd8e70d9ac73606e06b4e6731cce61b39c359b381d9c3ac3ad1d681b3a5d3a035a73398d9cc359b31ace60eb1e1e8f0366e9d0036ad46b935a366cc6b980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ecc7661d63ac19b30f663b30ece1d9c0cd983d63ac3d6833a747a187ac75875a3ad0674e8e9d0c0cecc7661d98ecc18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b64e5c8e7336399cc39c6e1ce39c06dab506e5b272d90db606ce6731ccd8738e70e71b80db560db2cd9721b81b39c6e1ce39c1b8f0e71cec039ad35a397272e40f2f1c3978e06d5a9ad35a0371ce39c3671b839b1cf06b63c0735a6b472e4e5c81bc71c9e38e436ad4d69a8039cb4e5a399cc733980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccd8e66c39c6c738e70366c738d9cc6ce61e70f380dba7406ccd8d9b51b366366cc3b3876701b74e806b4e6763b0ec76073a7474e80d69b64de0ec75c1d8ed039d3a3a7400db1ae4d7236731b3980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlrllr
