module

public import PeakReview.Proofs.BoxHigh.Part040

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7687 leaves, numbered 317550 through 325236 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1bc736f0f01ec3b1b78737003c73ce078e7c7806e6f06f40e7a1e1b4d963b1a9ce40f1e1d8d4f1b23761dc39906f0ec6c8dd874dc0d5a6cb35036f0e6e078dc39c76364736c37386e38078f0e770770d9b41cde3c0de3c1b8d69b340374736b606ec3b1ce69cd80733393696371b51ada26d39a38e400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrrlrlrrrll pass_llllrrrrrrllrlrlrrlrrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x79bb06f40e7a1e1ce4d963b1a9ce40f1c76358ec6c8dd8770e6606f0ec6e23761d3c0e59a6cb39603e3873378763646ec3a7806cf9874ed0737678039bae0737981ae3935b163ad86b89ce38d900d9cb1e3935686d1b526b4e59a8ce474d4f1b23761dc399835a72cd0d5a6cb3961c37169b4b1ad8da4d9b19c86d46b5a20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1bdc780df3035bc3b1a8f46f01e8dc39bb039669b4d96073d8370f1c9b8b1dc364d71b483b1b26b391d3c3b46b886ad5a079ec1b8371e1d8d9359c8e9e1da37103c71d3b0eb61b38c3767079c399b501bae0f3873383e61d3ad80da59cb1ce38e4db1600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrlrlrrrrll pass_llllrrrrrrllrlrlrrlrrlrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f9c6e07c70e66cd8d9e3501f30e9f46e1cdd800fc7074f8e98e6e01e8f9e878078f0d9a9b360d9b1b3686d0d9cd1e361ab5686b4d59a8c35b39a3e1b078e639b835a6b341cde0de83672c78e4d960da6cb1d8d4e721b500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrlrlrrrrl pass_llllrrrrrrllrlrlrrlrrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrrlrlrrrl pass_llllrrrrrrllrlrlrrlrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrrlrlrrl pass_llllrrrrrrllrlrlrrlrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrrlrlrl pass_llllrrrrrrllrlrlrrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrrlrll pass_llllrrrrrrllrlrlrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6d4b39635a6cb351c726d62c38
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cb34d6b459cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b5a2d3658e59a6d68b365871b26ad5a2d0da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6cb394d69cb346726d4b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f30e9e69ce039bb8f00f1c6d46b689cd39b0e3646b69cd839a7386c39c6e1ab5a1acd9a3035ada1b4e631ce370da36a479c6e0dc786d43c71ad36686b4e6c381ab4da59cb03ce3706e3c359b341e38d9b1b360d9b1ce61b507c70e66cd8e6c0d73639b81cd8e7835a6ce5806ad68b4da58d9b1b361b1b526b4d9a33906b4d9a38e4dad1639b1cd86d61ab5a26cd366c38d90d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e635b43b4d86cf0e0dd9e07c70e66ada0369672c6d3638e4dac5836c5a6cb1b38d8da4d5b46721b50f1c6d686ad689b34e6c363691ae69cd839a7386c39c6e1ab5a1ad3668e06b4e59a86ad36a59cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrrlrrlrrllrrl pass_llllrrrrrrllrlrlrrlrrlrrlrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrrlrrlrrllrl pass_llllrrrrrrllrlrlrrlrrlrrlrrllrr

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrrlrrlrrlll pass_llllrrrrrrllrlrlrrlrrlrrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab3963c6c9b2d0da8dac4d69b2cd471c8ec6b1d8da46ed0f3873381ad3659a872cd3659cb0e1b38ce4da58d6d1b626cd8e390dac356b44359cad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b7876351e8dd80f46f0737701b2cd4e726cb039bce06f41e364d7168ee1ccc6b68da41d8dc4e671c8f31ae1db0d6c435a72cd03cde60dc1bd0f0ec6e26b8e474d70ed86b881e38e9da1d9b0d9e1c1bb383e387335b40375c1e70e66c1f30e9da7301b62ce58e71c6c9ada2d00e59a6cb3961c6c9ab5a2d1e364dc5a3b87331ad8da435ad0d672cd18d966a6cd8ce4da961b1b520
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrrlrrlrrlrl pass_llllrrrrrrllrlrlrrlrrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrlrrlrrll pass_llllrrrrrrllrlrlrrlrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8f835a6cd0d69b35870da6ac74cf1c86d61ab5a23c71b4d8d9e39073368dc76364356b41bc3b1b23d1bb039669b2ce583659a9ace4d961b039669b58b3960d966b1acd668ce4da961b0e59a6cb3961b1b49acd5a3391e364d719c8eb8738e1ccda3690d5ab435a72cd1c369672c6d398e3936b45a1b46d621ab5686b4e59a30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrlrrlrrl pass_llllrrrrrrllrlrlrrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrrlrrlrl pass_llllrrrrrrllrlrlrrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrlrrll pass_llllrrrrrrllrlrlrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1acd6366726d2c3636a4d69cb3467239b1b51b626d3668e391e3c35a6cd0d9a6cd870d9b1ce686d61ab5a21ace59a1ab4d966a386d62ce58d669b3961c6c9ab5a2d0da8dac4356ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4e59a33936a58d5ad169b2c6cd8e6c3636a4d69b346721b51ad689ab4da9672c3390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7b8f03e3873399b46e3b1a80fc61d3e8de0e6ec00e6c6f06b4d9a1b34d9b0e1b4d8d9e390da8d5ad11e38da6c6ce720d9b46e3c6a1ad6837876351e8dd81ab4d9672c1b2cd4e726cb0d80f1c6cd399b06cd8d9b436a1b39c8f874c359cb3435a6b351c1ad9e391e360f1cc73706b4d59a839bb073d06ce58f1b26cb41cd3658ec6a78e436b01b2cd4d5acd19c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1af8e1ada6cd079b1cd839b1cd86d41d3cd8e6c0f363781b8f0d69b3600f66d81dc6e0f1e1acd9a07b8f03e3c1ccd9b1b36806d39b0e364d5ad168e6c7386ad686b3668c6cd4e66c3636a40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrlrrrrrll pass_llllrrrrrrllrlrlrrlrrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e0fa0ec731b38d91e70dc6d0e66b5a1b368e03e1b63647636e0f370738d81cb34da59cb03a79b0771b60e6e1b581ed8e703ce3e078f0d9a6cd601ada339369639b1cd86d1b526b4d9a38e41b8e364d6d168d9e1ad686cd9a31b34da6c3636a4356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrrlrrrrrl pass_llllrrrrrrllrlrlrrlrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrlrrrrl pass_llllrrrrrrllrlrlrrlrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrrlrrrl pass_llllrrrrrrllrlrlrrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrlrrl pass_llllrrrrrrllrlrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrrlrl pass_llllrrrrrrllrlrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrll pass_llllrrrrrrllrlrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad5a2cd9636a59a9ab4d668b9365871b26ad5a2c38
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cad35ad16728
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1f0db0e6c6b1b360e71b1b361acd364399b1b346cb46cd35360e6c7346ccd46cd35361ab34d60d9a6a6c6acc6b346b36358359b1b31ab1ab346ccd86accd636686b34d66c0d59a6b1b346cd3586b3636686cd363668d58359a6b1b346cd3586b4d8d9a1b34d8d9a36586b34d4d58d59a0d66b345a6cb1ab33535a0d59ac6b4d871b526b352e46cd3534d9359a1b50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3c3669b358366c6cda1b0d9e346ec3a6c1ab5686ad3966a30f1bc1e34d9a39b1b341b8e9a8e71cd0d69acd0738e68e66b0d66c6cd0d9a6c6b346d40e569ad68b3960dac59ca72cd359b0e39356a5870d69ac6cd3586d1b5a26b4d4ce46b34d93563566366686b5a1ad356688e6e1cd8734d8d9a1cd358d9b0d9a6a1b36364d58d59a1cd8e68d58d9668d666b06cb53364d5a359a6b06cd35363564d668d66c6b0d5ab41b33635a3669b0d669b2359b1b31b03569b52ce50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b36399ad0e36a4d5a6cb351723b1a6d351d398d9a1ab56872b4d66b0c6cd358d66c368da90da8d5cad136a59ca6accd35871b48e6c6b1b361b34d46b34d9361b2cd3586ccd4d366359a1cad359b06acb358d9a6b0e1acd358d66c35a8d69a90
  decide +kernel
