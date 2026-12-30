module

public import PeakReview.Proofs.BoxHigh.Part218

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7997 leaves, numbered 1695500 through 1703496 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrrlrllrllllrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e761e361ce8e9b03c73a1bc1ad8d98d9b0da6c6cd80f1ce1b86cd36366c6b0736358e66c3599acd03e39c37078e39b1ac6cd81e38d9b1b360d9b1cd1b34d40d99cc6b46cd8d6366c1accd9a6c1b34d8d9b1ac36b21ab5938da986b363668d9a6c366c6b1acd83666c6cd86cd36683669b346b51b2d380e9b1b361cd8d986b3635a3669b06cd358d66c359a6cd81b336366c356c8d96cc6d0733639b0d9b1b34366c6cc6cd350d99a6ac6b3606ad668e3a9396366c6cc6cb46ace1b33980
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.l.r pass_llllrrrrrrrlrllrllllrrlllrlrl pass_llllrrrrrrrlrllrllllrrlllrlrr

theorem pass_llllrrrrrrrlrllrllllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.l pass_llllrrrrrrrlrllrllllrrlllrll pass_llllrrrrrrrlrllrllllrrlllrlr

theorem pass_llllrrrrrrrlrllrllllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff0e07d80fe1c36738e68e6c0d9ce3639b06e38d9b1b340ec6b71c1ad98d9ab00fa1f079c366cd8e6c0d9ae46b360e9ad986d6366c074ec36c6cd839d876368371c6cb51b334d61accd986cd8d9b0d69b00fc3e07a6d876366873a39b01cce9b61b4d8738d83c7386c6b4d8d9a359b00
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r pass_llllrrrrrrrlrllrllllrrlllrl pass_llllrrrrrrrlrllrllllrrlllrr

theorem pass_llllrrrrrrrlrllrllllrrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l pass_llllrrrrrrrlrllrllllrrllll pass_llllrrrrrrrlrllrllllrrlllr

theorem pass_llllrrrrrrrlrllrllllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7e1f0399b6399cc0d9ce39a39b078d8dc359b1b3603cc6ce6c6e06ce6c6c399b3340f1a6b3474d8d9a1ad359ac1ad359a361acd8d66c359ad0d6b470736358d9b0d99b1b360d66c6cd1acd43669a9b3346acd80e6e1acd686b68e1b34d9a36b0da70738d9b1b30d9a69b4359ac6cd81b2ce58d6a71c9b3340e71b1b363661b34d4d99a1ab358d9b06cd58d9b0d9a6b06cd35368d98d9b1a8d9b1ac6cd81ab36364d69a35a6c6cd8359a6b3580
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1d8db8371b36c1ce360f386ce6d81ce39ac74cd9a0dc6e61acd680db471c9b4cd1b4d9cb0dac3698d69acd86c6c836669b2c6e36364d6b46c721ad359a0db1ce686b4d9a1b35a361acd8d99b0d6b436b1c1ce39b0f1b0d66b1b3360d66c6cd86b5a0d66c6cd1b34d986b4d4da06cb396359ad1b1c9b538d072cd636b1c69b330d6b40
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.l.l pass_llllrrrrrrrlrllrllllrrllrlll pass_llllrrrrrrrlrllrllllrrllrllr

theorem pass_llllrrrrrrrlrllrllllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7e3b1b83d879c366d803dc3cdc0ee68f1cc1e38d9a6cd80ec771b81dc78399b3636601f0ec739b03d8763730371b61b386d39b0da3661ccda6cd8366c6c39a69acd1acd803f61e6366d3981ec3b1b5807a798798d9ac1cec3b1b40f1cdb078e706ce668d9ac366c6b436c6b46b3600
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.l pass_llllrrrrrrrlrllrllllrrllrll pass_llllrrrrrrrlrllrllllrrllrlr

theorem pass_llllrrrrrrrlrllrllllrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f71c0fb035cec3a6c3c6e078e6c3c70d69b1b346cd8d81e38f0d9b1ac6cd83666c6cd86cd8d9a07c70f19b363668371b34d47334d580ef0e1b399b1cd81b366c734371c6cd35074d733436b1b3606cd8d98e66c3669b1b360d66c6cd1b363660d9b1b31b34d46acd60d9b1cc6cd351ab3586b3636680
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1fec1f01fa18e674db0db1b343d874d807a39f1b87803ef0e07d81ec7986e6366b073b0db1ad03c736c1e39c1b36364d9c68d6c6cc6b3603c7361e39c1b363668d66c366c6cd06d36366c39b1ac3669ac6cd3603e8e6c3c7306f0f0d9b1b34734d81b8e3669b1b360d9b1cd1b3636600
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.l pass_llllrrrrrrrlrllrllllrrllrrlll pass_llllrrrrrrrlrllrllllrrllrrllr

theorem pass_llllrrrrrrrlrllrllllrrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x77636c1e8e9b6039f078cd998ec726cd8d03c73b06f06b66366c366c6cc36c6cd1acd81d8dc369b0e6c6cd83966b1b34d9a03e39b43c7381f0e36c6d1b361cd8d9a06f0e39b1b34736360e71b1cd86cd36366c0366c726d8e346cd6c369c359b1b306cd39672c1ad359b0da1b333963669a6cd0db34356b4706cd6366c3669ac369ac6cd83671a6cc6b3636683599ac6cd3586b4d9a0d9b1ac6b361acd8d9b06b363668d6b00
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7d0f83cc6ce6c7341b39a68d99ab07635ac35b1b3603a761d8d9b073b0ec6c1b38d99a8d59ac359b1b34366c6cd1acd80e9b61b635a1e8e6c1acd8d9b0d69b0d69b1b3606b6358d9b0d9b1b30d66c6cd1b34d80
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f983ec0ee37381ce369cd606f0de0d9a73635a0e6b1ccd86d9a07c7386e0e673366399b0399cd36366c1cd8e6c366c6cd00ec770771b839c6b5a0763ce0ee386cd99a0736c36364d5ad1c7236c7361ad36686b35a361b34d4d68d9c03b1b39c6e06cdb0e71b50763730db1b36073366c36a356cc70e668e6c731b3351b334d586b38d981ce3666cc35a69b435a71b30d9ab1b361b363583a9669b3636636680
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.r.l pass_llllrrrrrrrlrllrllllrrllrrlrlrll pass_llllrrrrrrrlrllrllllrrllrrlrlrlr

theorem pass_llllrrrrrrrlrllrllllrrllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f61d8d6b07a3a6d803f8e70f1ce00
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.r pass_llllrrrrrrrlrllrllllrrllrrlrlrl pass_llllrrrrrrrlrllrllllrrllrrlrlrr

theorem pass_llllrrrrrrrlrllrllllrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.l pass_llllrrrrrrrlrllrllllrrllrrlrll pass_llllrrrrrrrlrllrllllrrllrrlrlr

theorem pass_llllrrrrrrrlrllrllllrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7e7c07ee07e6f0039f81e3c39b86cc3b1cdc1b369b60e786c01fd83ec03f9c0fb01f43e0f386cd9b606ce66c7360dc71ad36607635b8d835b31ccd6003f3e01f73b078e7401dc6f1839c6cd68378c78ec7381acd636669b2c1cd3672c36b03f0db8730f1d86ce6e0d9b01b8de3c0d9ac7334d9607b0ec6cda0f61d8db039c6c6c9b3536391ccd668d66c366c6b0371c9b38d1b63670d9a686b4e59ac00
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.r pass_llllrrrrrrrlrllrllllrrllrrlrl pass_llllrrrrrrrlrllrllllrrllrrlrr

theorem pass_llllrrrrrrrlrllrllllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.l pass_llllrrrrrrrlrllrllllrrllrrll pass_llllrrrrrrrlrllrllllrrllrrlr

theorem pass_llllrrrrrrrlrllrllllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ffc381f600ff4380
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.r pass_llllrrrrrrrlrllrllllrrllrrl pass_llllrrrrrrrlrllrllllrrllrrr

theorem pass_llllrrrrrrrlrllrllllrrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.r pass_llllrrrrrrrlrllrllllrrllrl pass_llllrrrrrrrlrllrllllrrllrr

theorem pass_llllrrrrrrrlrllrllllrrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l pass_llllrrrrrrrlrllrllllrrlll pass_llllrrrrrrrlrllrllllrrllr

theorem pass_llllrrrrrrrlrllrllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d8e8ec4eb45c8f8770f1d07ce0ee386cd9b1cd8078ce4e58dcc6e706b359ac1b4d9b0ec1acd366c36c8d6b4606e364dc6723673686e361b8e35ac369c0d5b3339606ce8da6399a366cb9a1b34d5a1ace3660d5b533935839669ab38d98e66875035ba9668b9350
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1dc3b60dc6db06dcd0ea0fe0fcde007c73c1cec36c61f87c0e6735a39c73603673639c6d078d8f1b0d666cd36007c3f03c7361b361d8d9ae60e71b3039d86e398763ce0db1b3681b38e4d6367386d46ad938733600db172729e398e71d23b98e7873606f0f1cd83669b398d681cf1c365acd0d9a734d86d90356ad9a6b0e3a93960e59a6d358db1ae1b360dacd0d6b34d61c356b31c7521d43966a6d336635a1d51b59a20
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l pass_llllrrrrrrrlrllrllllrrlrll pass_llllrrrrrrrlrllrllllrrlrlr

theorem pass_llllrrrrrrrlrllrllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7b83b61b8e83f1b981f87c398763b83e36c1b8db403786ec7606ce539b1c9b638d00db19d2729cf1c8e787370d9c0d5b2ce5835a6b3587439669cd8d8d9356b46721d46d9a20
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1fc0ff83f3800f878e878e8db11f1cdc1ec3cfc06e3673c7200fc1f701e34e5a3ce1b361cf0d6b435b4700fc1f67b0ec6ce801ce3939639f81b3c738738e906ce761dc3670372cd06e3c73b06e3660dd2cd0d6d8ce93961c078e70e6723cdcf01b8da73606cdcec0e6738d98d99c839a78cdc6876680d5ad9cb0ce93a9600
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r pass_llllrrrrrrrlrllrllllrrlrrl pass_llllrrrrrrrlrllrllllrrlrrr

theorem pass_llllrrrrrrrlrllrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r pass_llllrrrrrrrlrllrllllrrlrl pass_llllrrrrrrrlrllrllllrrlrr

theorem pass_llllrrrrrrrlrllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l pass_llllrrrrrrrlrllrllllrrll pass_llllrrrrrrrlrllrllllrrlr
