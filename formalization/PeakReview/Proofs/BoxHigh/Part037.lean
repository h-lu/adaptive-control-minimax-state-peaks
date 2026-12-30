module

public import PeakReview.Proofs.BoxHigh.Part036

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7603 leaves, numbered 286775 through 294377 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cd37873438eb344ed351639bb81cde606ae93a53adc1b3c3a873c3a8d6cd1076c3678639c67523e38733669ce606cd9a7360e6c73781d9a036b668b93941dc39c6399c7623cc6b9a73606e69cd839b1b876680dab9a2e4e50ec59a73639e0ecd0d5e353721357337217952183d4a8d5d4b34e6c7361d686ad689ab9c9ab0ba90cea93e54a944
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6c73e039c6e1abc6a6b0371e1ab99a1b34de1e3643a0ee3c1e38de1f0dc46f383cc6b6807337878d91f30e9d73803d1d3b6073771e01b2e93a535ae6c1cd370e1ccdc3a8d6b4403a9578d4d5c8ddb075c39c703d2a3956b8b4e584d5738e3cd13cd1617520e726a74e3c6e21d46ae59a26d969a8b1bb0f31ae0f46eb603659ca7338e4db4583659b2c7636936719c86d435ada1b3631b3c33a91d9e0f1c6d43c71ad36686b4e6c381b659ca1cb34dac59b2c307950
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d373771839e03cf0e1e33a6b587636686e8e6c0379874dcd8f00de61d373636073741e38d6b4356d18d9b1cc6c6d48dcd34734cd86cd8d981ada734369ce1c39c71b51ab523b31ccd86b63660e569b2cd60766399ab0d6c6cd0e747360d599a6ad1acd35835669a9acd1acd8d61ab5681b8cec6b47361b8e6839d1cd86e361acd358d66c0f1b1ce1b34d8d9a1b34d8d9a3669a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cf0e3b8c733771e07c635b34e681ba39d601add1bac1cf039ba1e1b9a68e666ac366c6cd0e9ad1cd8073cf0f03e31adc73473600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1af1bb8f01cdd039bcc1bc1e6ec1b8371e1d8d4d67239e1d8dc40f1c74ed0ecd86cf0e0de781f18e5ab6806ee0f38733683761d3b4d80dc59b2c7338d9366d19c80f8c733770798d6c1e8e75806b7473ac1cf40e6e86e1ad68d998d9a6a3b1ac6cd800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8d939c71c8f3873386cdb435b44359ab435a72cd470d6d169b2c734dc3636935a6cd1c721d46d688e9b6d079a6e0d9e1b06ecf03e387335a6cd01b4b396369b871b26ad68b41ad8b4da963c71b1b49ad39a38e436b06e3c359ad0d69b3470d9b1cd86d61ad688d6cd8e6c1cd8e70dac1ce38d69a8d9a6a6c0d5a6d4b3960e59a6b5a2d36586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x79bcc1bd037a1e1dc364d9b1b48e9d8766c3671c0371e1e635ada0f3639c1ce370da83771e0771e0f1c6b4d9b006ecf03b8f078e35ad0379c1e635cd39b00da6c6726d62c78e36a36b44d9a7361c6c80f8f0738dd9c1f1c399b581bcc3b1b69cd801cb7c70798d73639b01e8df180f46f38f01cdd07335a7360e69cd86c39b1ce1ab5a1ad3668c3cd8dc1b8e356b41cb669a3669a6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e6f8e073d037a1b879c399b4399ad39a1b4e6c383b1ada7341e6c6e0dc786d680371c798d73639b035cd8e781cd8dc35a6cd60379c781f18d6cd8e6806f38dc0ee3c1e3366c6cd80df1874dcd8dc039b1ce1b5a1ab5a26cd4e66c363691b8cd9a6cd8366c6cd86c366c731acd46b4d4e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ccde61e635b681e8dd9b803c6ece07379c06ce3935b168eb61ae31e3c3636a40e6f8e073d075ce0e66e1c371e1d46ad9a23b8f078e35a6cd073366c6ce60d9b1cd86d601dc783c71b58399ad39b0734e6c383cc6b69cd81b9b1cd839c6e1acd680da59ca6b4e68e3935ad1680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e8de7a1b80e6f8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ccddc781f1c399b8ec6c8dd874f006f30ec6b9bae07379800de61d8dcde0e6ec01cddc78078e366c6ce720d9b1ce61b5a0de1d31cdd81cb34d59b2c1ab3539c9b2c360d78e98e6f01cdc39e83669b4d96073798370f1b2738ce4770e6635b46d883b1b26b8e474f0eb61ae306b4e59a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7b0e9e6f8e073d00e6f8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7337c707c70e66f8e0f31af474eb701cdf1c00f473cdd0dc006f30e79ba1e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f1e0f1c6f3d0dc0ee3c1e38e9e69b81dc6e0f1e1ad36681be383e3873366c7360037c70798d7b0e9e6c73d00e6ee3c000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ee3c0ee3c1e38d9a6cda0379c1e635e8e7a0e6f8e0039a6e1d46da689b668b478f0e69b1bc3e1b8837878d91bb0f31ad81ab659ca0de1e351e8e9d6c06ad9749d286cb4d4eb61b36386cf0e3ad10e03c71b34d9b906cda371d8d43a86cda3d1bc0f2a355e393c584733761d8d7078ddc039bc1cdd81ab3963c726e2c0e6f381cf41e8db135e1723b3c1ce3873356d0d9cd181dc39c6399b46d23cc6b68769cc366e1c0d5b2ce5806ab966a6ad36961c749e59a2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6f0f0f8e1ccd5cd81ad7360e69cd875074f3639c0f370dc1b8f0d9ac7339c803a79b1ce079b1b8371e1ad366c06ee3c0f8e1ccd9b46ce980734e6c38da936cd45a39c6e1ad36686b4d9b0e1b363678e436b0d6b440
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cde0e6f30355e8d713717483d1e272c79c399da0d79a1ae6c21e950f1c9cb1d8d79a0f986b70c1e951ab5b8675275288
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cf3760de03bd0f078f0ec6ba1e8db11bb8f03b8f078e356cd0037c707c70e66f383cc6bc6c7377003d1bcf437000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8f0f31ad9b1cde01ae6c73780e6f06f41abc6c9b2e901cf379837a03cf43706e3c3cc6b5cd81d738399b87506ef0dc0ee3c1e38d9b1be0f1b2000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e6f8e06f40e7a1e1dc783c71d33c6c8de1d8e660399bc39c8f9874f406ec3a7a0e6ecf00f1666ba36935b17203cc6bd1bb41cde70079be3c073e6039ec1b87670e71c39c6d686ada23cc6b5b41ae69cd839b1b86d000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d9a2cd366c7361d646ab66c26ad92e433ca93aa53c66cd351b34d3586b33661b63668d66c1cb34d9a6b06accd358d669ac3a86b4d35a6c3a356c90
  decide +kernel
