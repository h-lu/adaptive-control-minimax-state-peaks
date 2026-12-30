module

public import PeakReview.Proofs.BoxExtended.Part034

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7710 leaves, numbered 270797 through 278506 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrllrllrlll : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7563ac2ba54d72e4d68e9d071b55ab0e1b538f186ce36b4ce91c3666d381acd9c366c2f4784d695d28d9c6c6cc6ccd8d9874e33a7446cd574836566c6b53360f58ec2cd61e566c06ab54d99c9ad1e4e80ec55a7339336731359ac71d6236c0
  decide +kernel

theorem pass_llrllrllrllrllrl : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e3393399cc4d75a239ae90d572d31d651b0
  decide +kernel

theorem pass_llrllrllrllrllrrl : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d572cd0e3718f19a372d353969a871b5aa31b63390f297495b38d8d9369b46ce1b38d83ad388d56a9b5698356ccd1c6e0dccc5b1cb0366ab65a6a0
  decide +kernel

theorem pass_llrllrllrllrllrrr : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6ad4d69a8db1c6e386da8e3986ce3731c369c6d8c0daad50d9ccd35a36c67272d078367334d399c9b071b5aa383a66769c3cc26d1ad536c71cc73391b398d720da1ae94e36ab691c0d726e4749ad37c19b30d69cb419b38d6364d66cc6b4386b72c5b31cb46b48b55ccd351c1e712dad24e5c879c67266b46d4f28dd06b6358759b0ece069cce4d68e9366b143b362ec4cd603969a9ad351acd8e3718d668ecc740
  decide +kernel

theorem pass_llrllrllrllrllrr : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r pass_llrllrllrllrllrrl pass_llrllrllrllrllrrr

theorem pass_llrllrllrllrllr : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.r pass_llrllrllrllrllrl pass_llrllrllrllrllrr

theorem pass_llrllrllrllrll : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l.r.l.l pass_llrllrllrllrlll pass_llrllrllrllrllr

theorem pass_llrllrllrllrlr : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e5a6a72d396838dad518db54672366b4d68e9d071cd59ad350e1b638db460
  decide +kernel

theorem pass_llrllrllrllrl : extended.l.l.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l.r.l pass_llrllrllrllrll pass_llrllrllrllrlr

theorem pass_llrllrllrllrrl : extended.l.l.r.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6be3c39c39e1e0ec761d38763b0f406b95cb91cb3b1c720766c3b81f85e27b0a3e38cf1e18ec761ce1d3b083d9a0795d3a24fa588e98fa74678987a80d66c6cd9b436c3b1c35ae5395ccc1b707638372575ca63a3a603b346cd69c0fe2a2a6bcccf13a719e21ada6b941d8ec1d63ace4e719e20f607c563b4c3a743d61e807b340
  decide +kernel

theorem pass_llrllrllrllrrr : extended.l.l.r.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad366c6ce1ec3783d1e0ed87b078f00d9b1acd668dc71cc6f0dc3c700dacd86cda6b40f3339c4e768787a21b34d69b1ce4e61ec370f1e0ec6bc1cf00758d9acd80
  decide +kernel

theorem pass_llrllrllrllrr : extended.l.l.r.l.l.r.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l.r.r pass_llrllrllrllrrl pass_llrllrllrllrrr

theorem pass_llrllrllrllr : extended.l.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l.r pass_llrllrllrllrl pass_llrllrllrllrr

theorem pass_llrllrllrll : extended.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l pass_llrllrllrlll pass_llrllrllrllr

theorem pass_llrllrllrlrllllll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x76339397236d86789e3390d5ad1b946d873387338d61b3358d99b1ccd0e9c726b63a3a7039ad58356b346e51b0d5acd1b946c74ce036ab560
  decide +kernel

theorem pass_llrllrllrlrlllllrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b54dc67272d1b4ce4d99a0
  decide +kernel

theorem pass_llrllrllrlrlllllrrlll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cd8e3670d9c6c35a71cd8e1b38d9c0d6b1ad86b63a1ad35b0e9ad80d56b4c72d3535a6b40e669ac6ce398e6687638e4d6c747381cd6ac0
  decide +kernel

theorem pass_llrllrllrlrlllllrrllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b3c787c0db0da72ce71c86d835b1ce393c7381b61cdca38359b1b3a6a366c6ce1d8d9b036c1b3c784d8daa73393671b06d03667a3d0f11adc8cd5a9ad351b34db1b01b335a6749ca399b54d6a06b4f1ce1e3d0674d68e9d0e9d10d69accd567280e5a6b472e4d686ccd98d99c8d66cc6b366039d1c6ce1b38e61b3966ce390f0db470e6d471b381ccda6d435b0d6c760d74e3919ab356a359a6cd36073366d41ccd9b50d6c06b563969a9b33939680
  decide +kernel

theorem pass_llrllrllrlrlllllrrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l.l pass_llrllrllrlrlllllrrlll pass_llrllrllrlrlllllrrllr

theorem pass_llrllrllrlrlllllrrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6cdca3b0d9c371c73835b1cb93c721b61cda386cdca3c3670399ab4d66a372e41ad9c1ada70ec1b335a6b1d35a1ce3939e0399ad58d6b0399ab356a356b41ad9c0356a6b4d46e3393968da66c9b3390399b1b31b38d8e66c1d38e4d731d876381b3566b4d40d9c6c6cc6ce366399b0763a3a4d6cc761d8e06d35672d3506b36668d728dc0
  decide +kernel

theorem pass_llrllrllrlrlllllrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l pass_llrllrllrlrlllllrrll pass_llrllrllrlrlllllrrlr

theorem pass_llrllrllrlrlllllrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b969ad1cb4e5a0e36b5618dab35a61c6d8c39cce4e5a399c9cce41e1b5a6a72d35a0e1b969a9cb4d6838dad5860
  decide +kernel

theorem pass_llrllrllrlrlllllrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r pass_llrllrllrlrlllllrrl pass_llrllrllrlrlllllrrr

theorem pass_llrllrllrlrlllllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r pass_llrllrllrlrlllllrl pass_llrllrllrlrlllllrr

theorem pass_llrllrllrlrlllll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l pass_llrllrllrlrllllll pass_llrllrllrlrlllllr

theorem pass_llrllrllrlrllllrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x73969a9cb4e5a0
  decide +kernel

theorem pass_llrllrllrlrllllrlrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b72c38d9c371c6cc39cce4d9b1b30786c7359ccd0e36703a66b56359b3341b1b366d435b072e4ec71d383a35a6a6b4d686b34d98d99ac6ccd038d72e466b56359a6b34d606c0d59ab51b334e5a37196ccd0399a6cc6ce398d99b07638e9c35b1d86b63a073566b4d40d9c731b3361b6b0e3670dc71b306b70ec36c70e99b4d6b41ad86ce7435b01b4d69a9cb4d681acd399a6b0e59d8e390db40
  decide +kernel

theorem pass_llrllrllrlrllllrlrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ce363670d9c731b38d83cc7474e1ada6d0ec35cc760369cb4d4e5a72d0359b3346ae5c86d6836669ccd8d9874b4ec71d21cd56ac1b58e8dc0
  decide +kernel

theorem pass_llrllrllrlrllllrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l pass_llrllrllrlrllllrlrll pass_llrllrllrlrllllrlrlr

theorem pass_llrllrllrlrllllrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1d8cf13b19c8db356a1c7631b66ad438ec60
  decide +kernel

theorem pass_llrllrllrlrllllrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r pass_llrllrllrlrllllrlrl pass_llrllrllrlrllllrlrr

theorem pass_llrllrllrlrllllrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l pass_llrllrllrlrllllrll pass_llrllrllrlrllllrlr

theorem pass_llrllrllrlrllllrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab5356a35d331c6d8c6d63391b4e36c636c71b8c0
  decide +kernel

theorem pass_llrllrllrlrllllrrrllll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b639726ce39c0db0e6d1c366b9721e1b8e0d59ad351b36366c3b1b3606d86d39726ce3660f06b563671cc6cd8d9c0db0e6b96870396738e466b4d4d69ad0d9c6cc76366c07335ab1ad681b94cd59ab51acd99a0d6ce81e8e743d1e838e9ad1d3a1d8ec3d80e59d8e3a7071ab535a6a3666b1acd359a039c7274e8e9c1b1ad3535a6b4366c6cc758d9b01b96335ab1acd668035a6a72d35a1b4ce4d99c8d99b8c6d33640
  decide +kernel

theorem pass_llrllrllrlrllllrrrlllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b3678f0f81b60d66c6cd8e71ce1e39c0db03acd86b4e99e8763b0f606d80eb3d161ad378f0674d68e9d0e787a01d68fc2cf4580d7272e47935c8766359b30eb1d980
  decide +kernel

theorem pass_llrllrllrlrllllrrrlll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l pass_llrllrllrlrllllrrrllll pass_llrllrllrlrllllrrrlllr

theorem pass_llrllrllrlrllllrrrllrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cb4e5a399c9cb43666d8c6ccdc61acdb1c3666d8c0
  decide +kernel

theorem pass_llrllrllrlrllllrrrllrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3c78763b036c36738e4d9c6ce0760e71ce39c3b1b3606d86ce59ce390f0367b09b46d8d9b1b361cce70e67303b36073d0ec761d8ec0db0db1b38d9c3671b1ce3607680f1e1f0674e8f431cb93a71d3838d69ad1ad35a1b363670d9ac6cd8078e3c7833a6b474e8763b0f6035cb919ab535a6a36669b34d9806b4e9d874ec1ec3a7606c6b4d68e9ad0eb1b358758ecc03c7a1674e8b1d38e9c3b1d8763a0d8d69ad1ad35a1acd6359a3b31acd9800
  decide +kernel

theorem pass_llrllrllrlrllllrrrllrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r.l pass_llrllrllrlrllllrrrllrll pass_llrllrllrlrllllrrrllrlr

theorem pass_llrllrllrlrllllrrrllrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1d63acd83d683d684e9e47a1eb08
  decide +kernel

theorem pass_llrllrllrlrllllrrrllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r pass_llrllrllrlrllllrrrllrl pass_llrllrllrlrllllrrrllrr

theorem pass_llrllrllrlrllllrrrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.l pass_llrllrllrlrllllrrrlll pass_llrllrllrlrllllrrrllr

theorem pass_llrllrllrlrllllrrrlrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e38e70d9c6c39b961e1b386e38d9c0d6b58e8761ae63a1ccd59ab51cb3666835b3835b4da1d80d56ac72d3968d99c9cb40
  decide +kernel

theorem pass_llrllrllrlrllllrrrlrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4e6c39c73878f036b4d4c369cb39721b6835ac72e4e71c86d56c1cda3c0f17c26d1acd8e71c9e39c0dac1cccf1ce1f036c369cb39721d80d99d8d68f43c787c06d3359ac6b4d61cb39c73806ccd69ac6b4d6872e4f1ce0366b3568dcb01ad3999ad35a3a743c7387c036674e8f43e11b3359a9ad351cce4dc73003969cb472e4e5a1b638db18db1c6cc359b4c6ccdb180
  decide +kernel

theorem pass_llrllrllrlrllllrrrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l pass_llrllrllrlrllllrrrlrll pass_llrllrllrlrllllrrrlrlr
