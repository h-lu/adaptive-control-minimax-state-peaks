module

public import PeakReview.Proofs.BoxSmall.Part041

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7963 leaves, numbered 325150 through 333112 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad3a751d274e8c675b0f43d1e833b31d98758eb063b4c747989d698e8ea46b1b38d98d9c6cc3699b1cd8e1b336367035a6cd86b4d6c1ad35b0e9b600f4599d63ac3ac75831d2cd8cd9c6c6ce386cd8d70d6c70738e70e747803d1575a3ad0a753a3a4e9748cd699b1b368dc1acd8d9b06cce635b1a7360d6c6cce6075b0f43d1e806bad1e858d699ad8d6c35b1e0d6c761ad3b03d1603ad61e87a3d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e8b33ad1d6875a3ad063a59d2c6738e4e718cd5a9ad35a1b0d69a6b635b03599b34c6b66c0d666b4e8eb1d8346ccd59b2c72ce581ad7898d6b4d603a75874e87a3d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b38e670d66ce0d69b3361ad35b03d1e1e88d69ad1ad35a1d3a3a740d9c71b386cd8e3b1c1d8e393a71d21b35a6b435a6b46ccd359a0359ae1b386b4d6c39c1a6b4d68d69ad0e974872ce58d9a366ad46acd96c80d69ad86b4d6c1d6c3ad819ae635c8ecc7660c6b63b0ec70d6cc761d88e9749d2c397272d1b33663667306b366359b0d66ce1acd70074ec39d0f47a0cd726b47663ac1a39674b1ac72d353666c6ce0d671b26ce39c00d69ab66c761cd8f06874d6bc4c1d78f0f130eb580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ba7467a318eb4c3acc7435acc7661d2358
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x75a3d0f47a0ceb475a1d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cbc70e5ce0e9ad9874ea1da3d039c738738f1c1ce39c366c76381ad3c761e3b06730d69b363c3b1e0ce60f8f0f833a7474e861f1e1e2674e8e9d0c039c7668e3a4ec5d21b38e71c371c738e0d9b91d38e4e9c721cd69ad1b398d9b01b35a39ab35606ce58e59a39ab5366c6c83666d681b937239d19a356a6ad46cd98d9b0d9b386cd80d9ac6e365c9b8e390397272c69ab535a6a366c7387363c06ccda6ce5800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b9372367361b4db0770ed80dc6e1ce39c1b8f0dc7381ad366730d69ccce60ecd987666cc03673b383d837668783761e1ba3c072e4e5ce0d9b8f0dc73836786e3701cd69ad1cce6399cc07978e1cbc436ad68e5a72d01b8dc7386d8f06e370e9e039ad35a399cc6ce60378e393c5c8735a6a72d35a01b39e1cdc1ce39e0371b398d9cc367386ce700f2f13721b99b1ccd8738d8f1c738039c7370e760e787381b36a36731b3661b3670d9b3806f1672c367336399b0e71ce1ce36000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x78e371e0f1c6e3c0d6a6b3726e478b06b535cb396306d35b38c3a6b66980e67273391cce6399cc1ad36d4763b0ec7606c35a6d58e9788d835a6d68dad0ec7878f036e9d01ad35a66b4c78b1b600d9b1d9ad0e8ecc4ecd871d9886ad4d973360d9ab53671b21e1b68e1cd6c3c36707363671c9ace39c0db35a6b40e6b61b6c0d6c72ce586d9ab06d36c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x72f1372369d3678ec3c7806b539ce3b1e1e3c01b4e6f860da73678b00e66c73361ccd8e67306b4d9d8f30ec7606c35a6d8f31d8763b0360d69b3b1d8763b036e9d01ad39c763b0ec7606dd3a0036763cbc4e5e20dd839bc5c9e2c1ec0e7726e41ec1b72ce583d01b372372d3968e66c733981e1d9b64386ce5a6b47336399b03c36cd961c1ce71b1ce39c1b8dc39c7380db35a6b40dcb9397381b6ad40d9ce39c39c6c39c7386e3701b66b4d681b972738e436d5800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x735ce39c3c60dd9a0db35876839bc587ac1b663c0e9d98749d3a30
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x79b0eb660ed876c0cf8f0f833b1d8763b061ee1dc1e3b06798f30ec760c1d99d8ec3c760c3e3c3e0cec761d8ec1818
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1dc9c39c6ce760da736c0d9b86ce7403b1bd871bce0f07b0e379878035cf0e7839c7381cb937239b1d378ec3c7806cd8fc31b366c6cd8763b006d39be18369d3678ec3c78007726c3674ecdc83760f31b96c9cb6701cee039dc9b907b0763738dc70e5e380de7000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e5ce1cb9c0e71cd8e9d8366c798f380db1cec1cd8e9b9c00f386b71e1cec3c1f0e39d8780366e3d0dc6ec0e786e3c06e4e5c8da6c7726c36cda81be136372d9c39c7381b66b4d6806cd8f31b6b478ec0366c6dce1bc0dad35a35b1ad8007789b90d9d8ec370f361db0763c0ec79b06f079c36d4da839d800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7b0e379c1e0f1c6ec3c0d78b31d69874e874eb4c3a740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6cdc3673683b8770335a6f84de1bc1d8ec21ad3678ec2738d9b0e71cd83b475a10767c330ecf1e1e3c1818
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d3acc3a743a747a0cd69b363670d9b1ce0f1636c74e8ec7601ad39672c66d8d81ad39b1ce1ce8f066b4d68d69ad0ec78435a78cd335a674e8681d68f423a59d2c6b1b396366c39ab5366c6c8399cd68369a73672c1adc0e59cb1ad1ab356a366c6ce1ace39c06ccda6ce581accd6c72ce5c83b6035ce33c7831d69b06b598ea1af1663ad30e9d00d9a66b4d699b30d69ab660d69ab59874d6c0f4586ccd6d8761d8e1ad9ad0ec3b11d2e93a580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1aec7878f0635cb39635835b31d69835e2cc79672c61d3b303d16374e866c6d5a8d9b1c9cd8f03706ccd8da6cd1b81d3a3a4cd8d69a9b34d91ce3c3c781b674e80d99b1b356358dae901d5b30eb60eb475a03b316752c6b46cd6c3c3670db1e1ae0d69cb3961b66ac1b4db073636b435b036699b356361ae706ada63b06b33566cb1a3b4da0d6b4c7600e9d1d274e8c66cd8d9b1b8366c6cd8366c6d336c1ad8d9b03ad87a1e8f406b33671c6e386cdc3c3b1c1d8e8e93b317480
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b38e739c73878f01cf2e4e5c81cd9e33c436d681cde3c30e766c0db3476b00da9ab51ba7474e838db356a1c374ce91c6d9b0e0d74e8ec7606c6d5a9b36366c0f06ce97623636acd9721c035ec38f13d871c86cec71cc78e398766c38f1c36c71ce00e5e272f11adb1a3b0ecc7435ccc7661d621ab5a35a72d0db1c6d8e1b38d9c1b363639ad1c36671b63806cd9a39b1b38d8e670d9c6e1b8e00
  decide +kernel
