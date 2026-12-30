module

public import PeakReview.Proofs.BoxHigh.Part079

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7901 leaves, numbered 619438 through 627338 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x73ce30e9ad97303c6f3039c71b2d986d34d9b0da86b933986b9b1b839b1c6cb50e66d1ab380dc673636366c1cd3639b0d669b341cd398da8d96a706e71c3999b334396b1b3606cb6638da98d9a3669a9ab1acd86ccd80dc6b31b3474db0e6c1ad34e66c6b07336358d99ac6cd0d96b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x72d99cd8366c7386d983971c6d4c3e31e3366c78d81ad72396c6d03a9669b2d9a368d5b26399a0d5734d871d5272c6e363c6c365ad3435a69cd8d61b64356c9c6d306e96683669b1b3398d686d646ab669b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1d4ad3659cb1acd68e3936b471a1d61ad68c6ada59cb0ce90
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1bb0e9ac3c6e0d66c6cc6b346cd8d9a0d9a6b1b347363661acd359b039b1b34734d86cd36366c1acd8d9b0d69b303719cd8d8d9b0734d8d9b0d9b1b341b36398d9a6a3666a6ac0d66c6ccd61b586d631ab668e391acd8d9b0d69b30d69a9b0d5a6c6ce03669acd86d1b49ad35363646cd8d98d668d59b0d66c6cc1acd3659ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b34d963b1b26b6390d69b34359ad1c3966b1b334d986b5a1b5a383761d35878dc1b2cd6359a6cd072cd63669ac35ad06cd8d98e66c359a6cd83669b346d03659cb1ad68e3936b19a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ccdd1bb81cde603d1bb073741ae3936663b1b31ad8d9039ba1e1d9c399b0d6b346b4e0e6d61d8d681e6399b0d6b1b383761d3583659cb1b38e4d6680ee31b8ce9d8763586e8dc06bd1b873c0f1b86e1b363668e69b00d71c9b6334770dc70e66d1b21ad3966b06b4d668d86cb396359b1c9b334359ad0d6b47074d6d0eb1b360dd1cd83699a6cb1ad8d4d9a0d966b1ad34d9a1acd6835a6b1b361cd8d61acd63666c1acd8d66c36b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrlrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x762cd36786c6c9ab68b90e8ea4f4a9635b4e61b3638738f0d6b436b1c1dc63c66b435ac6b3606cb35359ac71c9b3341cb358da71a6ccc36b41b2d38d935a366c6b1b360dacd4356b358703d4b34356d68e34e9618
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7c3a6a39ec0e59ac734d960d66c6cd961b583b1c9ae38e4798d9c35b61b6306ae59cb06b4e59ac3837a1e1d8d935b1c8dd87636701d8d4f1c8de1d8d9835a72ce581bb83cc73360dd1bb380dc71c9b4cc6b6c3698d9b86c6c83719a6cb1ad8d93671c721ad36680dad169a9b34d9672c368da4d5acd19c836b19a6cb1ad3966b0d8d9359ad1c721d9a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7635b0d9b0dd87358359a6cce635a0d726726b1b363670e66c1b59a0d69a734d86d46ad66383c6e1b86d8d98d9b0e6c7341d358d9b0e6c6c366c6b1b33607363639b0d65b34359b1b361ab640ea59a6b4d3669b0ec8d5b3463699a0d5acd35871d49d4b1b34d6359b0d669b343669b3474365a9b1acc1ea59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ccd8d9366d1c7235b4d86cd8e1b8e35ad0dad1c0d69b2ce5835a72cd61c36b471a74b1b34e6368da4d59b1b21d6686ad68c3cc7335b41b9a68e666c1bac3a6b606b68e393699a3999b1b31b34d41b638d3658d9b1b26b3435a6b341b363668d99b0e9b1b360d966b1b34d60d59ac6cd361ad680e95a6b4d668e364d6b46720
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b3c3a3ac4e96399b4e6c1b4e70d8736370ecd0d5ad183d2b0d5b2ce586356ad9b0cea4e5867523b8f06e38d69b341ccd9b1cd8366c7386b581d35cd8d83b31ccd581ad3668e364d6b467239b1cc6b351ad4e1ab3636606b368e3936a71a39b1c6b46ce1acd8d90d69cb360738e365a8d5a70d666cc35b1b346b360e59a6ccd36683659ac6b34d9a1d680
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x78e376707c70e66ae681ba3a79c6e00de70798e66b4e681e8ddc701b38da36935a73471c8d6d39c1b4d8d86e3c359ad0d6b4700dd1cf3381cf41b35cd0d738635c71d48ee31e33669b3606b5c8e66c6d406b9a6e0e6c6e1ad683719b6686ad9b0e0f31cb669cd06e6c70e666ac0ea59a6cd8e6c36b0dac63569c72035cdd0dc1cdd0f0f8c73359b41ae6c730e6c731b50737330ec6b601e339b99c1e635b07a3740dd9874d6c1e3706ccd58d66c3669ac36c6b1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrlll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd3787343a8dcb4d13b31639bb81cf41ce4e53cc733a1ae8d6c41d70d718d99d23a6b6c1d6e0d9e1c0d6da2d35078d93572375c1d8e6740db8b4d0e956ce3a8db44f316183e54ad0d572ccdb19a6cb0e3a93aa586356ab5c749ac33a93a9619d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x73d0f0dcf0e1b8ce9ae5cc1d8d661bb0e6d01adc734737037473873c1b34d639b1ad01d37370f03e31ccdc6c73600ee31e339b587635a1e8dc06bc6e1ce0f1b86e1b4d8d9b0e6c6c073ce383c9ad9b1ce01d3734c3b1b360dd1ce0e69b1b46ace1ccd1ad8d9a359b03999ac6ce1b3361ad358d9b072cd3669ac0d66b1ad1cd8d9a1acd3669b06cd36359b0db20e78787363668d9b0736366366c3669b1b3606cd8e6c366c6cd0d9b1b31b33500
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1afc61d35e8ddc60e78078de603e61d35cde43701cf41ccde61d35b360737c60379874d6d81cde607336364d6c71c8ece1ae3878cdb0db180e6f8c1ce1e71b8399e1b583719ad366c1ad39a360e9ad69cc1b998d66b01d9e0d9c6d0e66b4e61ad34d83a6b66876366c0dac669b2c6d34d8d93671a03cf0e1b8e3c9ada1b66359b06ec3a6d01add874da1cdc0dd1ce1cf06b6358d66c39b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cf60dc3c789cb1d35b60f86b883b1cce86b8e91bb3c0ece1e38f301ab5b86749d4a0e9ac6e46ec39b06b65c9a874ace5d1ae6272d0e0e66f30e9ad73039ba06f30e9ae6c780e6e8399ace6c1b4e6c38734dc3a8dad11dc63719acd6835b2d1ccd3601cf0f0ec6b31b3473b0e6c0ec7335686ce61bb0e9ac1cb35359c6cc6cd00f4a9669cce8d7344dc968f38f0738e356cd06b68d5c9c0dd4b343956b4d9a38e4e5870d5ccd35871d520
  decide +kernel
