module

public import PeakReview.Proofs.MixM1.Part0027

/-! Mixed root 1, leaves 549512 through 569268 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrllrllrlllrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6dad683783b1ad8d9cc31b66d10e6d9b1b3981b6b5a0769ad8399ce1ce39c1ab660ec6b636730c0d6672cd34399cc738d9c1d1d33a71c26b4d9b0ba51b33598b361ce366c39c6cd8356b30d71d1d46cce3b0dad06399cc738d9c19d35aa23669d1b8d8ea19ad4b46b6a506d0
  decide +kernel

theorem part_llrlrlrrllrllrlllrrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce3e1b0e71ec3780d9a6c6d363a60ec6cd8c6d1b63a1db0e71d83b1b3630e719c6d81d3839c6cd8738d9b06ad661b8d8ea359c6e1b5a0c36e26d91b63a1d8d636e30e66d819accd6c5a6a6c2d6c46cd3a369b1d60cd6a5a0f1f383dc073d1f3806d9368e9d0f1b38c6d91b8ce3b01e70e663b61ce3b0359b2e1bb183ce1c7670e71d073563999acbc0356cc6ab669a81e38de1b0e787b83703669c6e363a839b3631b3386b66879b0d9c760e70d9d8cd81d3a06e3b1ccc39a6d8371e4e1cd39a0d6c9ad436b499b1b66c4e5a361b34d68d9b1b3418e6e31b86b6687639c639b0db1b6069ab34d726a6c2d5b440d5ab0
  decide +kernel

theorem part_llrlrlrrllrllrlllrrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1bcce639c6cd80dd9b1b3980f398dce0739c3738359a6cd8d81da6b60e67386e39c1ad903e71cd8738e701bccd9c39c6cd807ce1e703ce1dc1b93636366e46b03b398e7381e39c39e3836666cd8e00d5b345d49cb1ac733639c6cc2d666cd31356cd1752356b25a6a0
  decide +kernel

theorem part_llrlrlrrllrllrlllrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlrrllrllrlllrrl part_llrlrlrrllrllrlllrrr

theorem part_llrlrlrrllrllrlllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrlrrllrllrlllrl part_llrlrlrrllrllrlllrr

theorem part_llrlrlrrllrllrlll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrlrrllrllrllll part_llrlrlrrllrllrlllr

theorem part_llrlrlrrllrllrllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1bb5a0de0ec6b6367309ce6d10dd9b1b3981b6d681da6d83673878e706b50ec6b636730835972cd34399cc738d9c1d1accd9a709ad366c2d6b11b336662cda961ce366c39c6cd8356b30da6c751b71370dad06399cc738d9c1d1accd9c708d9b1cc6e4d8e9c16b52d1b33598b074366c6d9361bc36373689b641d46d8b4d4d635a6cd85ad26d2c6cd08e9e16ad989b2e46b52b478e3a8d99a6cd8d84e9d85ab66236673345a6d4a16acd9a989acd397269ac2d690
  decide +kernel

theorem part_llrlrlrrllrllrll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrlrrllrllrlll part_llrlrlrrllrllrllr

theorem part_llrlrlrrllrllrlrlllll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x73c371b0e71e3703a71c6e3a3a83c99a6d9368d86cd68d9b341d4e0e71b3878e366c1ba86cd3699b0b5b4435b316ad9274ba46cd35a366c6cd0e36a4d56b4d14371e3c1cf1e07336c35ad0e69ce1b36681cda3c98f586d86d4da0db361b66c0d96cc6ab5a681e3c366c39e1b4d83ac66b668ea0da6b1b1b6370da61d1b58ed0e06cce71b0b599a6b8d6361365b316ba62369ccd86cd9b06ab5a61b339a89b34d6369b342ea40
  decide +kernel

theorem part_llrlrlrrllrllrlrllllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e4f1c73c39c70e7872e40f70f079c3b83a6c6cdb07368e66c03c71cf0da7239c6d3906b4e71c39a738c369b46c6d8da369873668db3601e70ee0f1c6cd878f0d9b039c6ce873c39b41d8ec1b34da66c369a6cd600ddc6b91cd681e4f1c78e8e71b0e71ce301cb71ce4739d036738c6cdc478db0da6d0f1b878da0db361da03b1e1cf0e71c39c6e306e39c371cf03c70da6d1b1b6368da61b3668db3400
  decide +kernel

theorem part_llrlrlrrllrllrlrllll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlrrllrllrlrlllll part_llrlrlrrllrllrlrllllr

theorem part_llrlrlrrllrllrlrlllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6f4363d9b1ce607ad8d9b01f1e0dc78e1cf1e06cccd9b183d3b0738e639c738356cc07ce70dce03d9b1b3980f386e783ce0d9b1a7363507b1d8371e386e3c781b3366600
  decide +kernel

theorem part_llrlrlrrllrllrlrlll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrrllrllrlrllll part_llrlrlrrllrllrlrlllr

theorem part_llrlrlrrllrllrlrllrll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x79c3b8371b61cb61b8dc39720da734738d86cda39c706d336369b46c369a9b35a0371e3c1cf1e0733635ad0e69cc6cda07339a3a66cd839731cdc8d6c0d96cc6ab5a680d9b4738c7368e711ccd369d1b0e70738d70d9a8e71b386e35835a8f1c741ccd8e71b0b59c69ae3a356136cd86d9b06ab591ae883b871e370e5c8f1e1cd39078d8ec639c8da6d1b4c6d8db0da6d073668db3601b9e0f38371cd1b361b8da39c70369cc736a3686ce4e71b06d336369cb46c3669a9b4d9a01e38e7139c762369b46c6d8da39d0730e67386cd706ce6366e06acb59a9a1ccd5cd039c731b8dc1ab646ce36c359c39c6d86e3a0d6a1da3b0d9a69b3635683b1e1d00
  decide +kernel

theorem part_llrlrlrrllrllrlrllrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6f9c3c0ddc7391ce680ee70f381b4e39e1cf078e7078e0771ce8739c0dc6e26cdc478db0da6d0f1e1e3683ad87600df174e07e1c396e3c343b9c3ce06d38e7873c1d8e781d8e00
  decide +kernel

theorem part_llrlrlrrllrllrlrllrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrrllrllrlrllrll part_llrlrlrrllrllrlrllrlr

theorem part_llrlrlrrllrllrlrllrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x72fb1e07b9c3b806ee1e1e3c35a3c7872d036e70f3839b1a78d8d407ce0fb1d80de38e786b91ce35a06ee1dc1e38d93c7873200
  decide +kernel

theorem part_llrlrlrrllrllrlrllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrllrllrlrllrl part_llrlrlrrllrllrlrllrr

theorem part_llrlrlrrllrllrlrll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlrrllrllrlrlll part_llrlrlrrllrllrlrllr

theorem part_llrlrlrrllrllrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x72f91f9c6e01d3e607cf9870dcf9c00f8f0e71cd86f439c03dc3b81b8e70d9ce0d9b1ad361cd8d9ac072dc738739c0f871b387a3c366c1ace36c366b86ad803ef41c1e5ce70e7a3807939ce1b9c1ce8e5ac39c6b903b9c3b81cf60e6c371ce0d9b1ad361b4d8d726c003e47e783e01cf981be6c6d81ed35b00fb87c07e6c73600f871b63b0e71e33878e3a71cc06f4e0f740db1b61b398d99ce01d8f0f1c6b61cf0e6c0e69ce1ce39c1d339c740e7386e7073636c39c6ce06cd359cc3c07b1e1ec3c36763839ec1cd80f8786d8f30e6c73878e39c700e5b8e68e7381f0e399c3d8786cd835c71b61ae35d0d5b01dc3b0e71b35878e35b039a73873639c1ad5356cd000
  decide +kernel

theorem part_llrlrlrrllrllrlrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrlrrllrllrlrll part_llrlrlrrllrllrlrlr

theorem part_llrlrlrrllrllrlrrll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7cc3e9ce03d1ee380db9ad06ec1e366c7339870dacd6887ad8d9b0378db40f4ec1ce39c371ce0d5b3078d9b1cce61c03e70ee073c743738366c6b6686d36366cd01e7386e7039c6cd1b8e9a1ab663669b5806e7837383c6c6d6878d8d9b039b1b1e38f261d9a3b3606ad98d5ac8371e386e3c706cccd9b1d41b4cd8da6c6c3a3a9d841ee1e0ee1dc1e368d9b0f1d1ccd80f9c3ce0739d0dce0d9b1ad686cd8d9b3403ce1dc1e3c366c3c7872d81cf0d9d0e71cd83b1d83669b4e8d86cd4d9ad01cf1e0dcf0366c6d6878d8d6d039d1b1ce361d9a3b3606ad98d5aa01ccd639c6cd0da356c9748d99b3616366d4a8e71b361e38dc6c1b3a661b2d98d666d350c73358e71b383356c974874ba4cd65ad3515d280
  decide +kernel

theorem part_llrlrlrrllrllrlrrlrll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x738f1b8371e3c0d9a746cd8da0d9b61b35a1ccda366cd0753839c6d361ce371b41accd661b2d98d69a6cd430e66c6b61cd34d9b0749ab5662da4752e93596d351439e3c1b9e07363635b0dc731b360734e6399b360e69cc7372368365b31aad6981ce3c6e0dc78dc0d9a71b363a83c99b1b5368d86cd68db341d4e06d39a366369b47330d5b26c359a9a6b8d635616e88d96cd16ad5989b35a39b3433a40
  decide +kernel

theorem part_llrlrlrrllrllrlrrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b973c369b4371cda03e38770ec3c6e1b361e3c397300f1c738da6d0dc78da0738e78639c738c369b46c78da369d06d9a3b3601e70ee0f1e1b361cf0da6c0e9c9cdb2361ce4e6c6c1d334da746c366a735a00de7368739c06f1c73c369c8e71b4e407678e8739c0dc6e27391e8dc39b439e1cda0ed87603c71ce369b439c74da0738e7870e71ce30da6d1b1b8da36986d9a36cd800
  decide +kernel

theorem part_llrlrlrrllrllrlrrlrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrllrllrlrrlrll part_llrlrlrrllrllrlrrlrlr

theorem part_llrlrlrrllrllrlrrlrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8f9b1b981ecd8d9b01b7386e706ccce6c6c0f3c1b8e70dc738356cc07dc3b03e6c73980de70ee0e71b1e38d6079c39e386e781b33366c600
  decide +kernel

theorem part_llrlrlrrllrllrlrrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrrllrllrlrrlrl part_llrlrlrrllrllrlrrlrr

theorem part_llrlrlrrllrllrlrrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlrrllrllrlrrll part_llrlrlrrllrllrlrrlr

theorem part_llrlrlrrllrllrlrrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cfe1c0de837d87b03da73601f30fce39c01cbb1e1ce366c39c73980f61f06d8db0d9ac7336680f1c73d0e6c371cd81ccd68e71d33439c6738e81dc3b839c73878e36703669b3986b9980f8e371e361b8f1d8078bb1d8738f1c6c3c71b3c601e738739c0f1c6ce9873e0e6c1b38db0e66b1ab603c7873c366c37873607335c39c733839c6738e800f27b9c3b80f6731ce7006fb0f81f39c373801f707c0df4db03dc03c761bcc1d3b0d9a6cd075b1b360dc6d41b63730d9a731b3639c0d5b346369b61ace661c87b83e0db1b61b398e66ce03cd8e73074ec3666cd03ce1dc1e3639c3c71b381b34d9cc3d06b639cc3671d1b38e8356cc600
  decide +kernel

theorem part_llrlrlrrllrllrlrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrlrrllrllrlrrl part_llrlrlrrllrllrlrrr

theorem part_llrlrlrrllrllrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrlrrllrllrlrl part_llrlrlrrllrllrlrr

theorem part_llrlrlrrllrllrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrlrrllrllrll part_llrlrlrrllrllrlr

theorem part_llrlrlrrllrllrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f66c6b1b3636681ce36b2d99a06cd8e71ce1cf0e70750d6c738e639c73821ecd8db49b0ec71b1b9a736136d480e71b669ac6cd8d9a039c738f61c39c73d680d666e934d06cd8f1c7387b0f0e706b500
  decide +kernel

theorem part_llrlrlrrllrllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrlrrllrllrl part_llrlrlrrllrllrr

theorem part_llrlrlrrllrll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrlrrllrlll part_llrlrlrrllrllr

theorem part_llrlrlrrllrlrl : start.l.l.r.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x766ed43706cdd5b341bad40372766ec3706cdb9c1b6c03b1b86e36c366f1806e63b636e6c1b6c0dce1ed36c0de39b401b8f0dc6f186e36dc1d007669b335839c6cd8738d9b06b583b51ccd8e71b30c3731b9c1d1b34d636c9b1acc26d36c2d66cc43b363668d9b1b3606e8dd86c371bb83780d669b934d60759b33439c6cd8738d9b06b581b670db8d8359b33439ce26d91cb69358763a6d87439ce239d1c6b366272e906b435cc6b9c1d1b33637269b3080
  decide +kernel

theorem part_llrlrlrrllrlrrllll : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cdb66b41bb0366ecd8e66ce0378da6b600db89b472cd1b8da6cd84db6239ad169cb036b4d9b0733670e71b360d99ccd06db0d9b1b3986d41b398e66ce0d5b30d99b1b8d8e987435a6cd871d2e41e6731ce36703ce1c6cd8793ce0de1b06e38e98dd86e1d8e3a036b4d9b0733670e71b360d99b336039c6cd8738f1b06ccd371b1d306e370ec743c7c1b878e3b035ccc1cce639c6ce0d5b34365d3345ba881acd3a5c66c6b03b879c1b361e70f3836dc1b06b337269ac1e366b44db236c59ca373686cd8d9cc36a1e366b446b4d9b0e3a97236c5835ac0
  decide +kernel

theorem part_llrlrlrrllrlrrlllr : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1dd3a1b9c1b361ec760dd3b03b1e36c1b40d9b674738ec0db66b406cdce39c39c78e06d9b61ce36c01b8d9ad136e236c59cb0db35a1b3636730da86e366b611ad8d9cc3a35b3170e6d174a03b363668dce1b1b36079c3ce836d86c3979c1bc6cd6836dc03669ac6db136396680
  decide +kernel

theorem part_llrlrlrrllrlrrlll : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrlrrllrlrrllll part_llrlrlrrllrlrrlllr

theorem part_llrlrlrrllrlrrllr : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x76e1c6cd1b9c3738366c0e79c1bb0d86e36d9b41b6c06cd34db26c72cc0db34e66b079c38d9b0f3871b360d5acc0e71b361b8dd86c1accd9a6878d9b44db236c59ca36d86b6366c36a1e366b446b4d9b0e3a5c8db160d6a1ce3663b1c6cd836a36669b64d8e5610
  decide +kernel

theorem part_llrlrlrrllrlrrll : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrlrrllrlrrlll part_llrlrlrrllrlrrllr

theorem part_llrlrlrrllrlrrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6bb1b835de383cf079c1da3d8369cda0f1d86d80f61e706e6d81f0f87873398e71b8d80e6e63738366c6ce600767838e9db03b1e38e71b1b21db0f38761e3b436c39c6c00d79c3783a79b1b361e37839b00ee3c1e63c783c5b36366c366e46cd803c5bd3ce0ec6cd81f9c1d8ee0079c3c783e2766d1b361f0dd8366d001cf30e743cf3074f360dc6e86d98e78cd06cd8da6d407ce3e078e3c783e1b1cc7b0db0f86c03d9a1d9c366c6cd86d3636c6d000
  decide +kernel

theorem part_llrlrlrrllrlrrl : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlrrllrlrrll part_llrlrlrrllrlrrlr

theorem part_llrlrlrrllrlrrr : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x766d9b1d1b363ac0dd5b3406cdb9c363b3a870f386e7076d1ab6683ce806d9b1d1b36372c00
  decide +kernel

theorem part_llrlrlrrllrlrr : start.l.l.r.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrlrrllrlrrl part_llrlrlrrllrlrrr

theorem part_llrlrlrrllrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlrlrrllrlrl part_llrlrlrrllrlrr

theorem part_llrlrlrrllrl : start.l.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l (by decide +kernel) part_llrlrlrrllrll part_llrlrlrrllrlr

theorem part_llrlrlrrllrrll : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6e71cc6ce3a703ce86cde270d9b9d18dc83599acd06d6c6cd86d41d3a39ad0d9a69b4d39587436ad6621ccdb63730d5ac1b9d1c0f8e1f06f31dc1b33673036d8db0d6a03b1d878cd358ed86731cad03e1b3698d9b71360d66b340ec761ccd639c6b078d99b31368d6b459ac3c74ec1cce8e71d0c78e9c46cd8e66c33a94d728356ac1ce8eb43599b3a36860752b4d3666cd16d274a6ac0
  decide +kernel

theorem part_llrlrlrrllrrlrll : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b38d6366c6d342d99cacd13669b345b52356b256a366c6d9361bc3639cda26d90751ad62e4e5358d9a6cd85ad626b62d1b52cd09b3358d9b1b342d99cacc46b4d365d269ac2d69356c960
  decide +kernel

theorem part_llrlrlrrllrrlrlrlll : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1be18f97381f80d9c6da4d86ec3636b4d9a26d903b6373078e36639e1b343a674e30738e9d8399d1ce36861ce39c39c6e383666cc365b31ba18d9b1cce61b51ad4b079ce1b9c0dc74d86e3a706ce8ea3671b580ed8d73078e368e786b0e9ab50371e3873c781b33a366c6d606cd3666c3a9d683a4738e639c7383666cc3666cd16c81ab662ce5353669ccd85a9ab52c6b40
  decide +kernel

theorem part_llrlrlrrllrrlrlrllrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ee1dc0dcf079c1b8db0d9b43c6e1b3680ee70f381b8f1b0e78e8366c6d46cd8d6b40373c1e7078d8e66c3c786ce606d398d9b360da726d4cd6c0d96cc6ab6681b8f1b839e3c0da6c74c6cd8e740e99a73a361d68eb41ad4e03e38770f0f1e1cd361e3c369cc07ce1dc0dcf079c1b8d8d9b343c6c6cdb00770ee0f1e1b4e61cf0da6c0e9b4736a361ce8e71b074cd8da6d1b0d9ac735a0373c1e7078d8d9d0f1e1ccd81ccd8d9b3439726d3366c0d96cc6ab698039c6cc738da6c1ad46b5356a89b34e66c2d1b33998b361ce366d0e71b8d83599b34c35ad1d1b3668dac18e71b31ce369b06d46b535aa239c67338da19d29b6a940
  decide +kernel

theorem part_llrlrlrrllrrlrlrllrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ec3dc6e037cc0f66b41bb0770e66c6ce61d0dad366c21ecd8e6c0dd9ad03ce1b8e70e738356cc1f0d9b1cce61d00
  decide +kernel

theorem part_llrlrlrrllrrlrlrllr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrllrrlrlrllrl part_llrlrlrrllrrlrlrllrr

theorem part_llrlrlrrllrrlrlrll : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrrllrrlrlrlll part_llrlrlrrllrrlrlrllr

theorem part_llrlrlrrllrrlrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6fbb03d81ece70e73803f8783db877003f3a0f81bda3d81ee01bb0f60e9d86cd366b03b636c1b8d6a0db1d8734e639b1cce06ad9a3686d8db0d669ad343a43e1e1d8ec366b47336681bb0f60e9d86cd366b01dc3c3c71cce1e8f0d9b0366b1b35a1ab99839b1b986cd398e6c7381ab668e803c9f072db3668d9cd03d87c1d9a6ce601b8f6738739c078e36cd6366ce00763e30ed36c1b1db0c73a35a8cd9475b1b360dc6b50ed36c1a36c6d86b335c61d273a36a300
  decide +kernel

theorem part_llrlrlrrllrrlrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlrrllrrlrlrll part_llrlrlrrllrrlrlrlr

theorem part_llrlrlrrllrrlrlrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7ce438f71c1f9037871b6c4da1b6c370dad366c26da40ee637381cf0dc6c39c6e37036699b34ea06ec6d839c6cc78e366c1ab660738e70e71e383669b335835ad1b46cd9a35a86399cc738e61ab646b53887ce1e70371e37073c781b4d8dac36c6c6b5a03b98dcc1ce366c39c6e360d666cd3a0371e370739e06cd8d639b1b3a06cda366b4399b1b366835a9d41ce39c39c6e383666ccc365b31ba8606ccd9a2d3a5358d9b1ccd85a6ad9a2d1ad2b40ec761ccd639c6cd06dd0d99cce8636ad48d69b36169b4a397636c1ce3639c6cc31bc366733187336399cc356a35a9c4d9ad160d974acc0
  decide +kernel

theorem part_llrlrlrrllrrlrlrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b39767346ce701dc3c3b358d9ad00f27ce70dce0396d9b346ce6c00ec7c61da6d8370f3863a746ad9866ce23b636c1b8d5b30769b60dc1b636c359a6cd39836a4e746ad460399bb1e61acd9a0dd3b0e81e70e3e1f0766b1b3581b6c7986ad9a01d8ec3b19a6ad1e6c33c636719a80
  decide +kernel

theorem part_llrlrlrrllrrlrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrllrrlrlrrl part_llrlrlrrllrrlrlrrr

theorem part_llrlrlrrllrrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlrrllrrlrlrl part_llrlrlrrllrrlrlrr

theorem part_llrlrlrrllrrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrllrrlrll part_llrlrlrrllrrlrlr

theorem part_llrlrlrrllrrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x796ea1e31ad399b1ce3613da21b6b2d9a6839c6ea0d9b1ce398e71ce09d3969ccd840
  decide +kernel

theorem part_llrlrlrrllrrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrlrrllrrlrl part_llrlrlrrllrrlrr

theorem part_llrlrlrrllrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrlrrllrrll part_llrlrlrrllrrlr

theorem part_llrlrlrrllrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7eb607d81f60fb00db761c35bb0f803f3837b03e361f3806dbb0ed81dd6c0e76d0035bd0dc1adb339c706f501b6c36e60d9a6cd86ad660db36366c1ad6383b1d87334d68e6727a2d06d49d8ec3669acd430ecdc1dce1b81cd8d8e6c6c35a6a78b4d5a06e36c35bc60d9a6cd86ad66079c3ce0ee1a78c6d6b0cf11e3d0e6b43b868e71b34d9b0749b5ac303666b351ad43b1d872d35a3c67278b41b5203b370d9f4381b9c366ce8d9d81ce3ad680dce1ad9ce1b378703a761b3a371d8039b34e66c26d6b11e8b5a9361d6b0e71b31ce366870db34d9a236c7985b3359a278b6900
  decide +kernel

theorem part_llrlrlrrllrr : start.l.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrlrrllrrl part_llrlrlrrllrrr

theorem part_llrlrlrrllr : start.l.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrlrrllrl part_llrlrlrrllrr

theorem part_llrlrlrrll : start.l.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrlrrlll part_llrlrlrrllr

theorem part_llrlrlrrlr : start.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8e71cc738e704d9b1b36366c2366c6cb6689b3635a90d9b1ce39c3a71ce09b36399b1ccd846cd8e66c73361366c6ccd9a20
  decide +kernel

theorem part_llrlrlrrl : start.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrrll part_llrlrlrrlr
