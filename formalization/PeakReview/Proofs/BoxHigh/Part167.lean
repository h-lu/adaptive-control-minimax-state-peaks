module

public import PeakReview.Proofs.BoxHigh.Part166

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7705 leaves, numbered 1293685 through 1301389 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7e1d730c7b3703b8e6c1dad00fcf01fc7806cda53c6da2734e6c2e40fe3e01fec1f9e001da8da7344e6c73c616d688eb94dc9b8b073639d8c387c3b863e707c783b5a0356d4ad0d9b4a736d1369cd85c841f1e0ed683b34d9b078f0e0f8fb807669e337207b19e3711de0f0eb5a1e3c20fc1f69cd01cad37166d4a0395a6ad728b3a940
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6d4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1fb07d80ecdc8ec673503e638e9b23a71cd07cc3b1d0f47383659a9ad3580fc3c1e71cd1ccd81e66c6cd83c731cd86b34d40e569ccb4d51726d5a29acd358d66c38d5a93659683e1d8c7b0ec706e5686ce536c9ab4278d9365a39b1ad0e356b3447a39c3c6c359a6cd0e69ac6cd86c369b1b346ac6cb486d43d874e1e3986b34d6359b07358d9a39a6b0d5a8734d6366c356359a6a61cd8e6c3658d9a6a68d9666b072b4d66a1ad34d9a2d935658d599a9ad08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e783c3ab5a1cd39b08f8f0756cd0766c78cdb4839e31ec3ce1e06d40dcad0d6d167529cd8e6c2da935a6e4d96172139b1e3c61c6ad9ca26e4dc58f1b89e3c2da90b6a47b0ee1da0f98763a0e569ad2d35436c9ce2e4763993666a1c3ac7331b3351d358d6686d5a1b2cd4d69b0871ab6ad167288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cad35a6cdc51726e568a2e4dcad163c6e273c2e91d723c713c669ab21c6ada95a89ab52cd5359a6b0ba91d8d98d99b0e6c6b4356cd0d5a6b1acd84d69b1b346c6ac871ab6a56a26ab64b365356669ad0ba90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7f8780fe3c03f07c1d3598d668e69ac1ce8e9ac3a71cd0d5a6b1acd0738e68e66c359b1b2359a6b1acd86ac1f0f0da6c6cd0e66c6cd86cb0d9b1b346ac6cb303f43e07a71cd1ce3681e71b473360f1cc78d86b3636681f1e0ecd8d9a0ecd351cd8e68d581b33535a3669ac36a3569b344d9a6a66c8d669a9a6acc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7f879c31f30f31d01fc70798eac1ec3a703e1f81da8da724e5a66a3a6cc6b3407ec3a70f1cc0f8e70f1b07c3c39a6b1b3600ff60f807f878078f8369b68a78d69359683678dc473c3b1b21b50e75a1d6399873a39ac1cad359a1ccb935636669ad08fa1f07353668e69ac1e38e6c39c6d0d5a6cd0738e68e66c359a6a35a6c6cd1ab00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7c7d80ecd366e40f8cdb48f387876a39a73441e3c783d8763ae40d5b68b3940fe780fb01ee19e35cd11e63c3a6b207e387561d639661d8e39ac0f9c1e63ac1ec3a70734d2d9356359a6b00dcad16729ce2d36b453c71c6ac9ab2d0b6a4e569acd160
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7fb81fc7800ff983e803c786b4da6da2873723678dc4386f0eda1cf08dd6d079a7360f1e1d40dcad0dc59ca73c2da935a6cd1611e3e0f1ada2734e6c2ea4756a39b1cd139a69a6ac837a1da7343c78473b4d0f2c73341ab656a0de6c7341e69a3c71b073ac3a6cc1ab52cd5359a6b078f0d8d69a935666a3666b1b343a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f5cd079b1cd839e1b507cd8e78c0f8ee18f7079e0f501e3c36729ba4da7345803f8f01ff07dc006e2da4da6cd85c8f1e1b5a1b34d9b909b36c8dc76d0e78438d5b8b39440
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e6c736e20f1f81b95a0fb81f9e01b2b4e785c9ad68b078cdc8ee19ea369cd10e0fc3ada1cf08f5cd079b1cd83c7c1b501f9c0fe3c037167529e3c2da935a6cd85c81fc7e00ff43e00f1e1c6ad9a26cd8e66d90b6a47c3f035a6cd50d9b91e339a870e71d36474e39a1b5686cb353569ac20f8f076a1d69b360e6c73c61c1f1f40ecd366d03e336a399b41ec3a70f1cc356b3406adcad167280d5b95a2ce50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7363e1dc30e356ce513726e2c78dc4f1e16d485b523dc1f1e0ed41f8f03e3f01d9a6cd8072b4da7345a6e568a1b64e785c8ed68739b09b8e6c38d5b394431d69b343c7863c6f81b95a1b394dc9ce2c23e33723b8676359073639bb0356d2b507375839b835c966ca6b2d35a0ed1ce273336474d98d668750372b436b459ca6cdc53c6c9b2d0ba9395a6b351610
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c3c79e8d91ed0ed39b078f0e00f61dc3f34e6c0f3639dc3078f8356ce503e78c7c3b181f61d8e1e8e703e1f41b9359639a9ad000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7a3a76d03c73cd39b403a55b4e6c2e4d5ad160f1b89cf0b91d6d0f1e13c78751ad3668870eb9a1e3c278f0b56cd11e6d1f0eb686c83f07e701ab4e59d283f3c07f1f801cb93a53671ae689cd8e6d90b6a41dc33d46d39a23e3c1dac1d69b360e6c7398703a81e546ad68b34d9b1d8cdb6885b95a26d2b4da7361726ad68b0b908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x78e7e6ed39a0739e6c73c60079bcf463da1da7343c01e39f961d6387a39b003e6c7360f1f81b50fb81f9c06b4dc9ad2c1b3723b8678e64383f0ed18f5874e07e60fb036729b535681f60f839ac9ab46cd3583b1d1d35874e39a1ab59a007e39f61d361e39a03e1d8f3639b003f0f1f1cd1cd80f61dc3cd3406f8e6c3c6d07c3c3669ac6b3607c3c35a6c6cd0e66c6cd86cb079b1cd0f1e1b2d43c71ab1b2d4d000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdf9c6e0771b83ab66ca07b8e6f00f376d039bcd39b007c6e273c2e475b439e13c78751ad3668800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7b0ec7f1e3cd8e6c07b0ee1e69a01f61dc3cd341f30ec740e7879b1cd0f1e1b2d43c71ab1b2cd0eb1ccd1b335807f30ec743d1ce03e8e9c3c6c1e3c39ac6b46d3400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f37f1e07c783b363641f8e0f31d5803c73ec3a70f1cc00f8e7e61d8e87a39c03c78f8e68e6c01b3f8e0f8c7560f61d8e07f183ec0ecd351cd8e4d8734d34d9874d66359a07d83e0ec6b31acd1cd8d683cc761d3661d38e686b34d6359b01f1ce1e3683e1e1cd358d66c0f8786b4d8d9a1ccd8d9b0d9600
  decide +kernel
