module

public import PeakReview.Proofs.BoxSmall.Part005

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7281 leaves, numbered 46505 through 53785 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrllllrlrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ae71c8cdb1acda6c0e99cdac0f2c6737306cdd035b1d874f06b4d9b0d69ad81bd1e06b4d4d69ad0e9d1d3a0738e4d6c6b61ad8f0374e8e90d6b4d46b4d6397272d01ce39c35a6b61d35b038d9ad35a1d38e9d03967638e4746d8d669ad3500ec7a61d3b06b4d738ce6c73830d69adb8c60397272d1b3366366721b33663666cc359b31acd980d6e1ad86b63b06b9723a3a6b356a0e66d83a6735a1d81d3a3a4d6b99c8e87987a63a06b4d4e5a72d0d99c9cb46db0cdc63719b300
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.r pass_llrlllllrrrllllrlrlrrlrlrl pass_llrlllllrrrllllrlrlrrlrlrr

theorem pass_llrlllllrrrllllrlrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l pass_llrlllllrrrllllrlrlrrlrll pass_llrlllllrrrllllrlrlrrlrlr

theorem pass_llrlllllrrrllllrlrlrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x738e363664da6d1b1ad86cd8e0e66c71d89b3366c3b0ec436ad46b4d4e5c9cb40
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad4d69ad0e5a72d1b33663666cc0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b336636668e671b31b38d83671b386b386b4d6c3a703a6cd69ad03566cb1cb3961b6ac0d966ccb91b2ce58735ab06cd8dc0d699b1b361b3635c1b336399b0d6c76074d6c39d0f47a06b4d4d69ad0d69ad1d63ac072e4ec5c8e59d2c366b4d46ad4d99a6a06b638e4d69c7235356a6b4d474cec435a69b4d680
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b35a6b435a6b46cce4e5a0d8db1ab3561c35ad351ab395a86c73638397272d1b8cd98dc67306e8cd98dc66cc36ac6acd586c738e1b4da3636701cdab506ad4e5a6a365c9b38e390dc1cb4d4d99b1ccd83666c6c9b38d8d710db60d69ad1b80
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r pass_llrlllllrrrllllrlrlrrlrrllrrl pass_llrlllllrrrllllrlrlrrlrrllrrr

theorem pass_llrlllllrrrllllrlrlrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r pass_llrlllllrrrllllrlrlrrlrrllrl pass_llrlllllrrrllllrlrlrrlrrllrr

theorem pass_llrlllllrrrllllrlrlrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l pass_llrlllllrrrllllrlrlrrlrrlll pass_llrlllllrrrllllrlrlrrlrrllr

theorem pass_llrlllllrrrllllrlrlrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6d8d5a9ad350e39b470e9ad871b30d69a9cb4e5a1b334d4d99b1b3381b86b635b0d86acd58d59b2c370e71b0356a6ccd8d91b2e4d71c721b6c1b4da3706b4d68dd0d9b06ce38d9366c71ad8e0d6c71c9d8e3b10dab51ad353969cb40d6c6b474d6839672c6b46d58d59ab06b9c035ad35a1ad35a3667272e40
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d4e5a72d0d99c9cb91b33663666cc0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4d68d69ad0e9d1d88d8d9ab1ab36586c356a6b4c69b1b4da360d6cc6b61acd6366b078a6c6ad4d99c6c8d972738e439b606b4cec7833635b1ad1b680d69ad33986b4d6c1d5b30eb6035a6b472e4d686b935c8ecc766039b1c6ce1b38e1b4da370d6c366c706cce6c3b0ec70d5b4d1d87621b35a6b43969ad1b339366680
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b35a6a356a72d350d8da6d1c36c6b61b1b383969a9b336366686ccd8d93671b1ae381b6c1ad8d6c3706acd9639672c3760e71b80d96c9b38e391b38e4e9c721cd9ad3506d3636d06b635a39ad5835b06b638e4d6c71d88e9668d5a9ad35a1ad35a366c6cd80d69b1ad8d6b039672c69ab35636686b66c0356a6b4d6872e4e5a3666cc6ccd980
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68e67272e435b31ae61d98ecc0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4d68d726b90f31d1d63ac0d8d5a9ad35a1cb93968d99b31b336606e0d69ad1ae4d6874e8eb1d606c6acd69ad0e5a6a6ccd8d668360d66cc6b3661acd98d66cc1d63ac27346cce4d99c8dc66e31b8cd983666d8c6ccd986b363699b0d9b1b36039b35a6b406b36635b30d66cc6b3660eb1d84e6397272d1b33663666c1b3366359b0d69b386b4e0736b4d4035a6ccd98d66cc359b386b3583b1e1e2369ba41ad366c6c9cd8f069cd81eb61d6875a3d0674e8e9d0c3e3c3c4ce9d1d3a180
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r pass_llrlllllrrrllllrlrlrrlrrlrrrllrrl pass_llrlllllrrrllllrlrlrrlrrlrrrllrrr

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r pass_llrlllllrrrllllrlrlrrlrrlrrrllrl pass_llrlllllrrrllllrlrlrrlrrlrrrllrr

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l pass_llrlllllrrrllllrlrlrrlrrlrrrlll pass_llrlllllrrrllllrlrlrrlrrlrrrllr

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e33663719b30db1b35a741c736c3873638db1837499b1b4d6386cd8d9c1acd8d9ab1a6c35b1b336036c6ad4d69ad036669a9b336366706ce36364d9b1c6b6381cd6ad40
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6db0cdc636d866e30dab51ad35a35a6b41b1d3566b4d68386d8d699ad35a0e39b35a6a1c0e99d3a1d389b1b35a6b435a6b1ae4d68361ae9d0e53636ad46b4d586c1d3a3a743363969ad1b339359a1b358d9b0eb1d81b83a747499b1ad35359a6a3b19e236036ad46b4d68d69ad03666cc6cce4736ac38dc636d19b306d8d66ac38dc70e6c71b30d59ab51b2cd9721b86cd8d86b4d68dc366c07366b4d680
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r pass_llrlllllrrrllllrlrlrrlrrlrrrlrl pass_llrlllllrrrllllrlrlrrlrrlrrrlrr

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l pass_llrlllllrrrllllrlrlrrlrrlrrrll pass_llrlllllrrrllllrlrlrrlrrlrrrlr

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7339399c8dd19b8c6e33660e6cd69ad071b6c31cdab50e36d861b35a6b43969ad1b3398d99c83636ad46b4d68e5a72d06c366b4d686b4d68d99c9b33906c6d58d69ad1cb4e5a0d80e6cd69ad03969ad1cce4e6721b8cd98dc66cc3a6cd69ad071cdb0e1cd9ab0e37181b6c0e5c9cb91b8cd98dc66cc1cdab0e3718db619b8c366b4d686b4d68e67272e41b1b6356a6b4d4386d69a8d69a9ad35a0d8db1ad8701cdab506b4d68e67273343666cc6ccd87368e3663671b03740
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ab535a6b4397272d1b8cd98d99b303635ad351ad35a397272e41b0d59ad35a1cb4e5a3666cc6cce41b1b56a35a6a72d3968360
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r pass_llrlllllrrrllllrlrlrrlrrlrrrrl pass_llrlllllrrrllllrlrlrrlrrlrrrrr

theorem pass_llrlllllrrrllllrlrlrrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r pass_llrlllllrrrllllrlrlrrlrrlrrrl pass_llrlllllrrrllllrlrlrrlrrlrrrr

theorem pass_llrlllllrrrllllrlrlrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r pass_llrlllllrrrllllrlrlrrlrrlrrl pass_llrlllllrrrllllrlrlrrlrrlrrr

theorem pass_llrlllllrrrllllrlrlrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r pass_llrlllllrrrllllrlrlrrlrrlrl pass_llrlllllrrrllllrlrlrrlrrlrr

theorem pass_llrlllllrrrllllrlrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l pass_llrlllllrrrllllrlrlrrlrrll pass_llrlllllrrrllllrlrlrrlrrlr

theorem pass_llrlllllrrrllllrlrlrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ccd93667239b56a1c6e31b6c3371836c6d61c738e1ce38d986b4d4e5a72d0d669a9b3398d99b0370d6c6b61b0d59ab1acd961b1ce36039ad69a83969a9b334d91b336364d9c71b21ba0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8cd98dc66cc39ab35a6b41c6dab0c7366b4d6838db618366b4d686b4d669ac1b1b636cd0e1ad5a8d9acd83639d87072d3968d99c9b3390d99b31b33661b3ce0e39b5a1c39c71ba3036d835a6b472d39686b34d68dc66cc6ccd981b835a6b46cce4e5c86ccd6359a3671b31b336606e86ad4d69a8d669b3363643603a6ad4d69ad0397272e46e33663719b3073a38d98d99b30d9ab1acd961b1cd8e1b4da3636701b6ac0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.r pass_llrlllllrrrllllrlrlrrlrrrl pass_llrlllllrrrllllrlrlrrlrrrr

theorem pass_llrlllllrrrllllrlrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r pass_llrlllllrrrllllrlrlrrlrrl pass_llrlllllrrrllllrlrlrrlrrr

theorem pass_llrlllllrrrllllrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r pass_llrlllllrrrllllrlrlrrlrl pass_llrlllllrrrllllrlrlrrlrr

theorem pass_llrlllllrrrllllrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l pass_llrlllllrrrllllrlrlrrll pass_llrlllllrrrllllrlrlrrlr

theorem pass_llrlllllrrrllllrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b336636672359b31acd983b31d9875a3ac0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7bc783398799b075a3ad067663c8eb1d60c3d6c3ad83ad1d6833a7474e860eb475a0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d68d99c9cb90d6cc6b91d98ecc0
  decide +kernel
