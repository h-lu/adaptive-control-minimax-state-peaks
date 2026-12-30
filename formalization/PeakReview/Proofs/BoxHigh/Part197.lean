module

public import PeakReview.Proofs.BoxHigh.Part196

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7420 leaves, numbered 1526219 through 1533638 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x79b1cde0378786af1a9ab90371e1ab99b90733637c1f0d90f2a0ee3c1e38e9c768dc46ec3ce1cce01ccdd7075c39c61be383cc6b9a73600f9874eb9b01cddc780738e393b458d6b686d39a2736370e8dac403ac5678d9365c8f31b875b4366c43aa356cb3944e956cf0e36a4d6cd1685d483c66c6cf1b21d46ad5a26ad97274a2e46ec3cc6b0f474ed80e59a6e2cd960d9672c78e4d71686c36d1ad89b370e364766e0e71c3c71ab5a1ad39a306ae5686b4da59ca307950
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrrl pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrl pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrllrrrllllllrrll pass_llllrrrrrrllrrrlrllrllrrrllllllrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x73636371b43ac8d669b34d136a5a39b1b86b2d98734d6399b0d5a86ad933983aa3aa55acb6633564d684
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x75b0d9c639e1c75a23b8f07336a1cb5a6cd839a7361c0ecb39439669ab68b369613cd1669cd8e38d5a4e5a179523a6da721e66399b06ec3a6c1ad34b93658d99a9b341cd38e364d99a35a6b1b3435ad06b4d6359a39b1ac355b34359ac6b361c0f52b0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ccdf07c3647cc3a75ce00f46eb60737c606cba4e94dae68734dc38738f0ea356cd1039bb073c1aba4d4ec6cc6cd075c399c359d23a6d973078d983ad2d3503cdf1837073c38f38f078cd6a1ad58e5a6c1d36c3a6b01cce9b61cd86e39c0dd874d873706b3358d68d669ac0355ce2ea4e945c9ca6b669cd0e6c731c39719ab23ac6cd86b4d60d5ab350da966a6ccd35a18d69a6cd3619d920
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrllrrrllllllrrrllrl pass_llllrrrrrrllrrrlrllrllrrrllllllrrrllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrllrrrllllllrrrlll pass_llllrrrrrrllrrrlrllrllrrrllllllrrrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6b70ba93a94f1c6ae6686cd37878d0e86cd3c730e8dba4e510e3b5749d28b4d13b69a8b3458
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrllrrrllllllrrrll pass_llllrrrrrrllrrrlrllrllrrrllllllrrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e33e31ade1cd1e3701e6c6e0e71c6cb641bb8e0f26b669cd00e79e8781f18d6e368f1b01e8ddc701e8dc39e0d6726b1cd98d683ad1cce386b3474da39b06ab669a0e69b1b361b51acb5930e673639a366c1b8e68e6c359b1b341cd8dc356a3669b2700
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e6ef0f01cf40e7a1e1e6f306f0371e1e70d9b0d6ce686d39c383a769cd079b1b8371c6d403c6798f339b03ad1b8e3a83771874dab01be383cc6b669cd03d1bac0e6c6e1d46ad689ab64ba472d66a3669a70d666b00f8c6b771874dac1e3701f1ba1b839e1c76366359b0e6c6c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrll pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ccde781e70e66d9a07cc3b1e6c737c003d1cf363780737c7807336cd0d9a73618e69cd867588d7c398e6ee01cde0de8369a9dc37139c5d2073e0dc369a770e64d97483c6a6ba474eb703adc1cf0ea07a54039bb8f01cdd06b73439a73618e69ce19d48f3639e06f0f0d9a7353681e33666cd0d9b1e361d4079c6e0f1c6ad9b903c66ad9b41b363c730f2a0f8c6b770763587a39d601bc6c73c0e6e1e1b34d4e6b1b403a9573372375873583ca8e95733a3724d684d56d345d480
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrl pass_llllrrrrrrllrrrlrllrllrrrllllllrrrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrllrrrllllllrrrl pass_llllrrrrrrllrrrlrllrllrrrllllllrrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrrllllllrrl pass_llllrrrrrrllrrrlrllrllrrrllllllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrllllllrl pass_llllrrrrrrllrrrlrllrllrrrllllllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllllll pass_llllrrrrrrllrrrlrllrllrrrllllllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ce6f0737603c6f07373d0f80df0db81e3c3799876366873a369ac03b1b6e1cdc0739b873703c6dc1cd8d9a39a6b0036e1cde07637370e6e039cdc39ce06f0db83c6c6cd87363580ee1b39b878d81b3c731b360e6c7361b363668073cf03e3c1b8dc7361b8e680e6f1e06f1b60f1e1b3636680f1f073b0da6b0e6c6cd06f0e9b0dc7360d99ac6cd1b34d606e39b0e71ad0d9a6b1acd8359a6b1acd86cd3506dc39b0e6c6b1b360e71b1b361acd8d90e69b1b346ccd46cd353600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e3c3e31adc6c73606e5a399c6d06f330ec6cd80e79b1e07c635b34d06e8f1b6078d8e70d669b30d66c6cd1ab0d96a66cc399ab1ab346ccd80dd1cd86ec3b1cc1b336358d99ac6b41b58e598e668da6b1b3435a69ad340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f8c3a6f1b1b80e6e8371c6d3539c6c1ccda371cc3acd06cd39b0e356c91b71b1ce0e6e1e1b34d39a6b03c66ad46cb9a3035bb0e6c3c6e07a3760e7835c6e49ad1d6366359a0738e369a734d839b1b1b8da1ab5907718e674db0e6c371ce035b3639c1cd8dc3596cd01cab59a6b0baa4e539b31ad1ce39a1aad646cd34d9a6b0ea1ab53340eb1ccda86b39873cb0e6b06b4d36669ac1b2e4cda98d68d99b1b2d931b3436b20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllllrrllll pass_llllrrrrrrllrrrlrllrllrrrlllllrrlllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x74de37c60dc0ee3878ce9b9b1ce0758e6706f239d80379879e0d9cdd83c73a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlllllrrlll pass_llllrrrrrrllrrrlrllrllrrrlllllrrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e3e0f8c72e79b1e0798e5ab641ba39e5c01b7473873c0e6e1e1b36635a3b1ac6cd01cdcf43780de39b81e3c371cd1cec366c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrllrrrlllllrrll pass_llllrrrrrrllrrrlrllrllrrrlllllrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7c6399bbd0f03b8c73379a6e07718e66ac1ba39d00dd1cf3c3c00dba39e78780e7a073790f0dba39d839e073743c36b1acd1b3361cd636681e33a6b1b346cd839c7346e361b34d8d9a07c635b3639b03736398738e365a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7377039e83749ca75c39c7439c7479a20ee1cc9ccba4798d6cda0f34e6c1ce370ea07b459a0ec6a6ae91d3cd3703cb1cce81f3459a1d2adc78751ab66c26ae4ba42371c7c70d9ad39b035cd39b0736370eb40e9e6c6e07718e5b33501bce3703b8f078cd69b36037c61d3734d039a7361c6d26b3668b91b8e356a35a6cc63669a6c6c81be30e9d6839ba0dc71d46ad9272d1b56359a3666c0d6cd8e68736398d5a873338d598758d9b0d69ac1d2ad669ad00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6ef0f03b8f073375b81d7839c7506f8c3a6d9a73800de61d378df183700
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrlll pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e38f31af8731cdd70079b1cdd039bc1b86e4e53b873386b3a4073cde60dc0ee31cb9e5878d61ba39c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrll pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6f8e06f40dc787c70e66cf1c8de1d8c0d6f0f1a8f46eb601cddc0e6f303569d29d8d936719c80ec79bb07379c01e6f8e073d80de8787670e71c399b51ada23cc6b6c1da7360e69b87000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrl pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlllllrrrlll pass_llllrrrrrrllrrrlrllrllrrrlllllrrrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73798370
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrllrrrlllllrrrll pass_llllrrrrrrllrrrlrllrllrrrlllllrrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f1bcf60dc073740
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrllrrrlllllrrrl pass_llllrrrrrrllrrrlrllrllrrrlllllrrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrrlllllrrl pass_llllrrrrrrllrrrlrllrllrrrlllllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllllrl pass_llllrrrrrrllrrrlrllrllrrrlllllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrrllllll pass_llllrrrrrrllrrrlrllrllrrrlllllr
