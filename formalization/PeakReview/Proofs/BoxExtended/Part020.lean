module

public import PeakReview.Proofs.BoxExtended.Part019

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7941 leaves, numbered 155272 through 163212 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllrrrrllrlr : extended.l.l.l.l.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e3c371ad873a0e6738d837386e7078f0e6d1cda0e71b8dc07368e9d0d731adb186b98dc80e71cc6b98dc8e9c1b36686ce34dd1ac39b46db06cb1cce6d0d99839726b4b6980d738e1ae366c1f0b9c737078de03a7478da1b4da369b4073399b0da6c371ac78d86b6c35a35b86b41cce9c3a67300
  decide +kernel

theorem pass_lllllrrrrllrl : extended.l.l.l.l.l.r.r.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l.r.l pass_lllllrrrrllrll pass_lllllrrrrllrlr

theorem pass_lllllrrrrllrr : extended.l.l.l.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cd6d8e0e6b69b036c6ce39c73c1cdc073672e4d7203d1f21cd6cc39cb69b00e5a6e39c370dc7386e06ce5c9ae472e935c81b4cd8d9b86d8db0738e6c1b4ec36c758371ce80d9d8b939723a574b901b39c730d9b36366c0d673c370dc6c1b39726b91ae4da00
  decide +kernel

theorem pass_lllllrrrrllr : extended.l.l.l.l.l.r.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l.r pass_lllllrrrrllrl pass_lllllrrrrllrr

theorem pass_lllllrrrrll : extended.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l pass_lllllrrrrlll pass_lllllrrrrllr

theorem pass_lllllrrrrlrllll : extended.l.l.l.l.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x738e70db86e781b3c760d9e3b00ee4dc8d7626bb10371e386e39c1cba4e5d21b8db60da6d1b4e71b36036c6e7381b3636736366c0366b61b39c7381b34d6b0d99b36370d9b01cd8e73639c0d9b1b3371b86cd801cced85d9b09e7382ed8d9b047662ecc4ecd8d85da6d1b080
  decide +kernel

theorem pass_lllllrrrrlrlllr : extended.l.l.l.l.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x738da6c373c1b9e0738db1b60dc763b00ee4de239749cbb1039789cbc472e9397621ce39b836c6d86ce71b36039c736c1b636c36c738d9b40366ce706ce71ce0738dc371b87370e6e035b9372356b901b3673836738e7039c731b8d8e71b81b336e1b706b935a006cec5d89db0bce11d2e93b3179880
  decide +kernel

theorem pass_lllllrrrrlrlll : extended.l.l.l.l.l.r.r.r.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.r.l.l.l pass_lllllrrrrlrllll pass_lllllrrrrlrlllr

theorem pass_lllllrrrrlrllr : extended.l.l.l.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ce66cdb03b39b40d9b3686dc36e0dc6cdc1b8d9b80736e46b9397880dec707ce079c36e1f06f0e66d839e1ce39b600e6e4f23976278bb6100
  decide +kernel

theorem pass_lllllrrrrlrll : extended.l.l.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.r.l.l pass_lllllrrrrlrlll pass_lllllrrrrlrllr

theorem pass_lllllrrrrlrlr : extended.l.l.l.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cbc4f23a5d89d8bb10
  decide +kernel

theorem pass_lllllrrrrlrl : extended.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.r.l pass_lllllrrrrlrll pass_lllllrrrrlrlr

theorem pass_lllllrrrrlrr : extended.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x738dc6e0f383b1b61b39c73835ce3a701d8db0dac6e5cc039c737381b9c39b0d9cf06cf0e7473a01b8dd0e9b7079c399ce8db401b39c35cc39c7386e370e6e1cdc039b873706e366d839b81b8dc39ae61ce81b371b83678dc0e71b636c1ce36c6d80dcc7336c706d8e66d8e073366c3731c738e70d9ce0366ce1b339c731b400db1b46ce70e71b8dc06e370e71b0e71b38367386ce706e39d0dc7381cdb30e6d0db386b5986d8db3000
  decide +kernel

theorem pass_lllllrrrrlr : extended.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.r pass_lllllrrrrlrl pass_lllllrrrrlrr

theorem pass_lllllrrrrl : extended.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l pass_lllllrrrrll pass_lllllrrrrlr

theorem pass_lllllrrrrrll : extended.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6f1788dd8bb10e6f21b4d68e71c78a738f0ec581db06cd8b1b397272e435a6e351ce3c36c58e71b86d8cd039cd8366ae51c686f1723728d9b1b36874738a6cda367339836e0d9b161cba4ada9c6ad668ea19b3283b383729b163b1789d8bb11d2e4e97486e369b439c7339836d36a0d9b519a39c6d3721ce399cc1b35a6ad41ab5356a33435c9ae46c6b4d35a68d65b2c876a61b362c6b935c8d8d69a9ad351b332d999a0d6ad4c356a6c581ad5a9b072b94da8d8d40
  decide +kernel

theorem pass_lllllrrrrrlrlllll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b36359a6cd1ce334d9c6836cd83658d9b1ccd8dc69cc1b366c1b8b0d9b1b36334d9c668e95d286d986ac6cd8d9c69b8d1cad90d6cd83658359ad19a5ad8cd26ad4cb2d699990
  decide +kernel

theorem pass_lllllrrrrrlrllllr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e34d9b1b835a39b86c738d9e0d9b81d38d372791d380d99d3346c6cb64d65b2360d69c733670d6b06d3359b2d1b036c6b61b38738d6d839b81ccce9d1a1b8f0db1d839c7383a5d89ae4396d386b51b93c86ccd66b50d9635ac6b01ae634e98d6a5b235ac3596b26ad4686ccd98da39b86c6d361d38d3a71cc0d5cb1c6cb93568d80d6d31b1b4e86cb59cb46358d6d26c0
  decide +kernel

theorem pass_lllllrrrrrlrllll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.l pass_lllllrrrrrlrlllll pass_lllllrrrrrlrllllr

theorem pass_lllllrrrrrlrlllrll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b638e71b636c1b60e71d3723a741b4734e6a35b1a9ad8d4366b40db1c738db1b60db06ce6638e69cc6b635369b06b580db46e86ce66ce0d9cb6701b39e06cd9b8366cdc0e71adb0e8738d6d8740dd1ba1e4e5a8f272d4072db1c396cd688d6d31b690d9cc6738d8d6c1ad63351b2d69c396a0d99d2d0db1b619a9b4da36351ad32d699a1ab5306e8dc366b61ce0d6c366cdc1b35b81ce36c760e71b3a06e8dc3c9b51d3a03a74731ad936a3a741b46ccd8d4d6c6b0d6c669b33435a6ad00
  decide +kernel

theorem pass_lllllrrrrrlrlllrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6cdce0d9b9c0d9ad1b70db0dc6d8ec1b8d9b01b369cae50366e706cdce06b66371b1b370db0366b635c9b4039c6c6d8db0dce1b9c06b69b46c1b536371b86cd730ec1b8dc36c7606b5a3a35b361d0da746d8e80d72b94d81ccd8db1c6d8d835b4da360d6c6c738d9b8366e0e71ce1cdc06b9726b91b00
  decide +kernel

theorem pass_lllllrrrrrlrlllrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.r.l pass_lllllrrrrrlrlllrll pass_lllllrrrrrlrlllrlr

theorem pass_lllllrrrrrlrlllrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x738e6d8399e386b98738db1b0f1c735b0e700e71cdb06d38d731b39980d9b1b3c781b39c3b1e1b9c373807370dc39b86c3a71a6d3a398371ce1b61b8e4da1b370e5b3a0db1ad8371b61b3366b41b8d6e006cd68d69e38dc70399a6b46ce36639c6c6cd8dc00d731cb6c61ae635b21b63367a3d06c35a6738d37274730d8396b98e1ad6980
  decide +kernel

theorem pass_lllllrrrrrlrlllr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.r pass_lllllrrrrrlrlllrl pass_lllllrrrrrlrlllrr

theorem pass_lllllrrrrrlrlll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l pass_lllllrrrrrlrllll pass_lllllrrrrrlrlllr

theorem pass_lllllrrrrrlrllrll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6cd8e715ce326cd8ad9b19a0f38365366c738cd39c668d9b19a6cd8cd06d9b06cb0d9b1b34ad9b1936a1e46a9b36366c669b363346ad43b30d583a9d455ab4d5a8b2756a550
  decide +kernel

theorem pass_lllllrrrrrlrllrlrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b633672dc91a34da5b3a5a3872c3a5b1ae916aae5a9296b358cd725d26ab644d50
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd730da6b660d69b46b63666d8d80dc6d873366b40d9ccd86b3666b06b4d99b30d99b4d8d81b636c366d1ad680d6b58c6b691b93a1b4ce71a736361b4396b3968c35ad31b6903673358761ad9b0e87368ec35ad8741d98bb313ac5d9886e36366e1b8368da6c6ad1cb4d65c8359ab4668d6cc673358d6b06d4cd4366c6e1ad361cccda5c86ccd56a61ab532c6ccd98da3666b4c359960366cc746cd8d869b3369b0d1acd8d6352d9c6a46cb935686b2d64d5a8d0
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrlrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e38d39c68db471a6ce34365c9cb2d64366c6c34da6c6e34da1ace5a1b36361a3a574a6c6ad4c6a5cad3635698d48d9572c9d4356b26ad44
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrlrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd9ab50ec3b361366e3568761ad9b0e83b25d927662ecc436bc1b6781ce366d874366c6cdb0ec073c35d3506d3728e5c9aae5906ad5356a8b1b5e0db0d9b1ce3b0738d780e674ce60d69cae51cb93965cb20d56a6ab5466872b5b1d1ad9238d56b524e52db1d1ad631ce371874ae5a1ad9c4b726355ad486ccd55aa91ab52a0
  decide +kernel
