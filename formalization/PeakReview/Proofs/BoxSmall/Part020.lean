module

public import PeakReview.Proofs.BoxSmall.Part019

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7818 leaves, numbered 154426 through 162243 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cce4e6723b19cc78ce60d9ad35a1b3398d99cc3666d8e1b336701b6c1b56a399cc73361b638d98d99cc0dc1b35a6b4366731b33986ccd9c3666ce036d836ad47336364e66c6ce06e072e4e5c8e6731cce60d6736386b399c1ad366c6c6c35a6ccd80e6b4d68d69ad0356a6cb99a1b5a38d9c36c71ce0da6ce586db06d8f07368dd0d701b5a6a6b4d680e5c9cb473398e67306b3670d66ce0d69b361ad35b01cd69ad1ad35a06b4d4e5a6a3671c6e386cdc3c35b1c0dab535a6b400
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78e3761e0f471bb0f03671d2cd1ce38e71b0dc71ce370366731b339ad06b635b606b663666b635835b1d9806b3726e4770e3b13b61d1d206cd34e71b1ce38738dc371c1ad8ec3a70e9d874835cb39636681ce34dc78738f06e38dc781ad4d6cd8c3a76983a6b669874ea0366e4dc8ecc5d27662c0d699ce3c371e0e71e1b63c0e9d19e8c1e59cb1ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ce9e5e26f107b07378b93c583d81cee4dc83d836e59cb0780d9b91b969cb47336399b03c3b36c870e72d35a399b1ccd81e1b66cb0e0e738d8f1c73839e1b87638e701b66b4d681b97272e436d5a81b3c71ce1ce361d8e39c39c780db35a6b40dcb39721b6ad400
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ab5a365b360d66e9d1d3a0e1ace74e8e9d0706b4dec3e06e0d69aec761e3b03700e6b4d68d726b9039b1b6a6d438ec70dab53572d071e6c38372d9396ce06db0770f06d9c6cd86ce366c0db60ecdc87806d69ad1cb4e5a03969cb47336399cc1ace74e8e9d070d673a7474e83835a6cec761d8ec0dc1ad39c763c3c781b80735a6b46b4d681b36c8dad353969cb41c6d9b0e1cd59ab50e36c707399b1b361cce70d9b036d836cb39721b8366ce364d9c721b6c1b5b0dc036b4d68d69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6d4d5a8d99cc6cce61b38dba741c3671b74e8380db60d9cce6399cc3b61c7631b6ad438f181b6c0d9ad35a1b3398d99cc3666dd3a0e1b336e9d0701b6c1b6399cc733986db0e3c636d871b8c0dd80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ccd8e66c399b1cce60
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b7386f0366c6d39d8369cd78f0f80366e1b39b600f386cde707873b93720f606ec3c39dc9b07b0036738cf11cbc70e5e2369cd9d8f0f1e01ad4d9cd8f1606d39af160da6b998075a399cde38e4f1720f5836cd687839b97272c1ec1d9ad0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b9c6e3c1cb9e03726e47363b1b66c0d9b1d9c36ad68d9c6cd8039b1cdbc3e01cd8ec6e71b361ce39b000ece1b39d878763b360dd81bce0f43b1dc9cb906ec00d9b8f0e9c39e1c872d9c3978e0d9b1b966c36b4d68d9b1b3601b3398d9ac6cd59b38c06cd8eb1b366c6cd86cd8e6c0366cc6ccdc738cf1e001d68e71d8db36583760e6da1e0ec6e5c9ce3906ed06db360ec00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cbc4dc8
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b937236d68761dc386d9ad0ec3cc4366d46e3398f19cc36cd5871b8e1b68e36700
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6e38e71c3c71ce3c0dc9b91d8e8e93b317486ad4d5a8da66cc6cce61b38d9c3671ce01b358dc6cb9371c72072ce58d68d5a9ad351ccd8d9c3671c6e380d99b4d9cb01b9363ac59d2c365ccd1cce399b06ccd8db1e0d9b1ae0d99b1cd36d06cd8d6e00d9b1cd8dc71c9ad8e3c40e59cb1ad1cb4d4e66c6ce0d9b1e1ad8e1ad8ec3b1c06b5b1cb39600d69ad1ad35a1b6ad438db618db56a1c6db0c39ad35a399c9cce41c6d69ad1cb4e5a0e1cd69ad1cce4e6720e36acd5a8700
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3b1b6c9cb906ec1d36cb3960dd81d8f2e4e5e20de60e6e5c9e2e41eb00e6c6e3398dc6730dab5356b41c79b0e1b566b4d438db4700
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab5a35a72d0db35a6b41c6db0e1b66b4d6838db618735a6b473398e6720e36b4d68e5a72d070e6b4d68e6727339071b5a6b472d3968380
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b71e1ba3d81e38dc7a0366c6d8d8ee1e0dec3e06c766e43c0da6d879c3b36a06f8636c3cb93721b56a6ad400ee4d86cf1e1b87638e7073b0f0ec7706e00d9b68f60eb1c371e876381b64e5b23763b0ec781b1b659b2e43706cd8d8dad8781bc78788dba43738e4e71c86d9ad3503669b61cd9a36cd5801b966c367638e70e71e0eb476c1b8736c3c00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6cdd87a1cecd837606e8f0e7987b00dc7638f18db61c78c36c71d8e1b67a0e3cd8700ef13721b99b1ccd8738d8f1c738039c7372ce718376836d68760e6f1987ac1b668f01b3636d871e31b68e37186e99d3a0e36cd870db1c6d8e01bc59cb0d9ccd8e66c3c71ce1ce3600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cb9c39788
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdc71ce3c1b8f0e761e036b4d68e5a72d03b93721b66ad40d9d8e39c3b1c7383b1d86e1e70ed839e01b5a6b472d39681b96e3872dc7036cd69ad00df0e39d87826b99cc7339847724dab5a21aec79b06f079c36cda839d8135cce6399cc2378bc709b969cb440
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x733636c6b4d68d726b906c399b1b635a6b46b935c8382f4e8f583361e9d1d63ac19b04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1eb475a1eb419d68eb43d6830f5a3ad0eb47a0ceb475a1d68eb4182
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cce6399cc3671b4e1b38da7035a6ad4d69ad0e9d1d63b0361ad356a6b4d6874e8ec7606c1ad35c9ae45d63ac26c35a6b935c8bac7584d80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a74f30e93a751d233671b386ce36706cd8d99b0d6c6cd81d6c3d0f47a01ad3a59a66b8d9c359e0d6c6b61ad3c0f45817a3d09ad35a6b46b4d687663b30eb1d606e0d69ad35a35a6b43ac761d63b03702eb475a10d69ad356ce39c39c7230e9e59a60b4d69ad35a35a6b43b1e1e3c0dc1ad3566ac6c6e05d68eb420
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad3c599d3a3a7431ad33566ac738ce7181ad98d6d3581aec787898d666cb93671c8f160d6cc6b672c607a3d0f446ce36cd69870d9c6d68e0d9c7635a74763b0386ce39af11c0eccd8766c1d5a3ad00
  decide +kernel
