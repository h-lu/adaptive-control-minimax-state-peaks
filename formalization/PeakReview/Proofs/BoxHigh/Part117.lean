module

public import PeakReview.Proofs.BoxHigh.Part116

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7654 leaves, numbered 906744 through 914397 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x79b1b839e1e1b9353a7a1e3710371e1b4d37878d906cdc8dd87635d0378b4d40f8e1ccde61e635ae681e8ddc7801ccdd874dadc0737c700e6ee3c0737981ad730e69b874399b8751d9a23b8f078e3669bc3c6a078cd9a78e60de1cd1cde06b5749a800d5e353617527529bb83b86ce0de61d35cd39c03959ccec35736135cd85d48371c749d2c6b9a7360e6c73c1d9a0e6c6e1b69a86ae66e4307a958399c749d8b1e69b8371e1b668371e1b6686b366d0e07a9586ad5b3721c79527952c20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8ddc780e6f3035cd39b073639e0ecd0736370ecd0d5b3618771e0f1c738e72379c1e6399e6803c71b8f1c8de61d35e6806ee0ec6ce0f473ccdc039669b3cd0d738635b8675200
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllrllllrllllrrl pass_llllrrrrrrllrlrrrrrllrllllrllllrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllrllllrl pass_llllrrrrrrllrlrrrrrllrllllrllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlllll pass_llllrrrrrrllrlrrrrrllrllllrllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7cfc7037a03be60f07d0f0f3873378735873767801af1ce1cdd039bb073c1ce4e58ec733c86b36601d373743c0f8c73375874d61e376000fc61d35ba39e71839e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrllll pass_llllrrrrrrllrlrrrrrllrllllrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccf31af9874dcd3701cddc7801af473ccf01cdd039be3073c1e69b8371e1d9a0dc71b6686ad9b0c3e31ccde1cd1e3701af1b1ce0e6c786b34e69b001cf3743c0f8c7339e7870798d6e3639b01e8df1800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllrlll pass_llllrrrrrrllrlrrrrrllrllllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d8d73771c0e6f300dcde60de073d0dc3e38733798798d734e6c07a3771e007337474f3783701cdf180e6ee3c073741ae6c73839b1b86b4d9a0dc786cd6367341b36367390dad03b8f078e366c6ce681ccdc76351e8dc0dc74c73706b34d9ac0074d737983780f3c386e33a6b9b1ce079c70dc6734d8d9b01bcc39b9a6000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c70f1c6ee3c0f8e1ccd9b47a3780379874dcdd837a00399bcc3cc6b9b1cde00f46ee3c01e8e9e6e86e039be380e66cd8e6f01cd8e6f30355e371365c81cdc39e83578d9365c839c9ca74d760f61af08795079ba1b8371e1e635b0d6b61b4d8e0dd9c1dc783c71b5a00dc7874eb703adc1b3c3a837c70798e66cda39b006ee3c0f8e1ccd67360379874d73639c03678751b5a26d9a2e4733669cd83669cd86c39b1cd86ad9a1ad3668e000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlrlllllll pass_llllrrrrrrllrlrrrrrllrllllrlrllllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6f60f0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlrllllll pass_llllrrrrrrllrlrrrrrllrllllrlrlllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x79be381cf40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlrlllll pass_llllrrrrrrllrlrrrrrllrllllrlrllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d3e8ddc780e6f300
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlrllll pass_llllrrrrrrllrlrrrrrllrllllrlrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f1c35d3cde0dc0ef0f06e3c39a6c6ee0f86c80fc70798d7a3a75b80e6f8c0035f8e0f31ccd9a73603d1bcf437007cc3a6b9b873d00e6ee380f1c6cd3787306f0e723d1bc0d6ae93941e3639bc0db4d0d578dc4d96861ae6ee073d039bcc1b875c3671d4399c7988f31ae69cd81e69b839c6e1d980371e1d8e6635748dd9e076783c71d601d35ad83ad86cf0e0df1c1e6399b34e6c03a566e3c3a8d5b344d5cd85d4800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllrlrlll pass_llllrrrrrrllrlrrrrrllrllllrlrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cc
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllrllllrlrll pass_llllrrrrrrllrlrrrrrllrllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f307c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllrlrl pass_llllrrrrrrllrlrrrrrllrllllrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllrll pass_llllrrrrrrllrlrrrrrllrllllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f9c0fa0edc1bc3a86f0ea35b4d11f8783c678d4da375c1dc39980e66cd8dd87636701f0f1c8f474eb60356cce93a5803b8733673c39c81ccd9cdc8367b83b86cc1e541d3ecf03ce1e38e83e61d35cd8de003ec3b1ae839bb8f007b0e9d9b80df8e0399d1ae689b98b479c6e0dc786ad9a0f1c6ad9b06cd3787343a801ae726a2e9394e9e878d711f8e0f31ad734072ae71c75274b06b62e9394e66ae6c1b34e6c3a8734e70e8ecc43a86e2d34d6b98734dc386cdc38eb443a8f58b3440
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1fb701ff07803ef807e6076e0dbe06da6837e07661af1c9cb08efc0fcc07e703e83b61bc31b8ba91f1c399b34e6c0d6b9b0734e6c3a807d0e3c6e26cba474d6b9c0eb61b3c3a80f31adcd07cc35b847ce3703b8e1e38d5b3601d2ae69b8751b6689d9a2c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllrllllrrl pass_llllrrrrrrllrlrrrrrllrllllrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllrl pass_llllrrrrrrllrlrrrrrllrllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrlllll pass_llllrrrrrrllrlrrrrrllrllllr

theorem pass_llllrrrrrrllrlrrrrrllrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cd368ddc1dc39c703d2b0d5ce38ec4ec584d57338f24e5a1752379874d734e701e37c6078e3a8d5cd84d5cd175235cd8e707370dc35734d606e3356c8d96cd1c06ce69cd839b1cdc1da6a0e6c6e1b69a1ab9a6c30f3c3c1b8ce9ae1b346ec39b01ad9b1e360dc6c7386b2da680ea55b93539b1cd0ea8dcb4d44d6c9720758d99b4359cc3a6d6873660d56d334d60d5b26749ac7338d8d5b2636687540
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c783c71bc3c6e23798798d6b9b003c66f0f1b237473b01bcc3a6bc83c6f303717274a6b5cc39a6e1d4359c6d480e9af473cf0f01cf406e6e87839e1c7c635b34e6836d1cb30ddc61d35b400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrlllrlllll pass_llllrrrrrrllrlrrrrrllrlllrllllr

theorem pass_llllrrrrrrllrlrrrrrllrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1fc60f83cd8de06f0f0d9a7339c81b8f0d9a738e68399b91bb0e6b0796681f18f19bb3c0f31e33a837473cb8035ba39c39b81e378370d66d26b476358d9a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrlllrllll pass_llllrrrrrrllrlrrrrrllrlllrlllr

theorem pass_llllrrrrrrllrlrrrrrllrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f61d3cd8e7c01bdc7803ee3c07e607c6c737c039bc1cf41b4d3b8738c6cba40e7c1b86ccf1a9aba41e364d6376c1dc35e1c0f4a83bd0f078f0e9ae6736075b836787506ee3c0f8f078e366d1bb0ec6ba001e38dd6e076783c71d41be383cc73366d1cdc00df1c1f1c399b34f1b01ec3a79bb06f006e3c3a8d6cd1356cd1748e66cdc8f474f4078e639bb80e55e8ec4f1681cd8e6e8355e8dc4d968372729dc399d0d746b921d5000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrlllrlll pass_llllrrrrrrllrlrrrrrllrlllrllr

theorem pass_llllrrrrrrllrlrrrrrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f878e47cf03ce1ccdcd00f878dd07a3e6c73601cb4d4e66b668734e6c387339b0cea40f878f41be69b8072cd35e686b9b09ae6c33a906e8db136c5a3cd3706e3c356d3506e3c36cd0d9a6ce721c0f52b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrlllrll pass_llllrrrrrrllrlrrrrrllrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f7bc07f1e003fe4380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllrlllrl pass_llllrrrrrrllrlrrrrrllrlllrr

theorem pass_llllrrrrrrllrlrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllll pass_llllrrrrrrllrlrrrrrllrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cdd839e8369cb1d8d9399c720e726cb1d8d4f1b21ad683b1cce1ae3a46eb60ecf078e3a06b6c5a72872cd35c6726d2c30f1c74d70ed86b8c375c1e6399b01bb0ee1cce0de61d35b603966b1b8ce4da581bcc3a6b69cd039bb8f00e71b1b49ad39a38e46b69cd0da6c70e71b86d61ad688399b46d89b4dc38d91d9b836786c3c71ab5a1acda306b4e59a80ea55cb34dc59b2c38da4d72cd168359ad19c9d4b1b2ce58d71c9b62c36a36b135a6cb3961c6c8750
  decide +kernel
