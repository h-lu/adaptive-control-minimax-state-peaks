module

public import PeakReview.Proofs.MixM1.Part0036

/-! Mixed root 1, leaves 726038 through 745772 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlrrrl : start.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2da6c4d5ad2365cce4d49ab5a4365ad26ad91b2d69356b4837386d8738d6c6b60d9ad35a06e70db0e71ad8d6c1b35a6b6016b636c35a9ad435b1b61b5368356c9b363646cd2db1b84d696e70db821d3a2d9b346b69a10db1d1b63a1d38e706cd364d69b2365b9c37226ad690e9d16b5a36c209b36373a1b9c0d69ba7437380ba746d38738e706cb5b1b6135ad8db0872e635c8d9a6b46b64da86ba7104359ac6c9b363646b5936c86b64d6a356c9ad41b9368e9d1b36635b30738d69b6035a74e8dac760e71d8e80b9c731cb91acd935a8d5ad26b64399763a21ad35a6d86d4da1b4e369c04d69b369d0dce06cd731b9816b4da6d1b53686b9435a738e70d820
  decide +kernel

theorem part_llrrrlrrrr : start.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a356a6b6435a6b46b4d6a0d5b26ad91ad8d6c26ad4d5b236c6d10da6d1a6d368d1ad35a3535a6b46a1ad35a35a6b41ab64d5b2366cc6b71b04d5b26b646b636c20
  decide +kernel

theorem part_llrrrlrrr : start.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llrrrlrrrl part_llrrrlrrrr

theorem part_llrrrlrr : start.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r (by decide +kernel) part_llrrrlrrl part_llrrrlrrr

theorem part_llrrrlr : start.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r (by decide +kernel) part_llrrrlrl part_llrrrlrr

theorem part_llrrrl : start.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l (by decide +kernel) part_llrrrll part_llrrrlr

theorem part_llrrrrl : start.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8e3670d9ce39c39c7381ad39c738738e701b66c6cd8366cd8d9b01b39c738738e70366c738e70e71ce037336366c1b371b1b3600db1ce3639c7381b399b1ce3981d3669b360e6ccd9b01cce639c738738e70371b86cd86cd8e6c366c6cd80d9b1b8d8e71b06ce3670e6c7361cd8e6c0366c738e70e71ce06cd8e70e71cd8738e701b3639c6c6e360d9c73873639b0e71ce0039c731d9b0dccd83ac6d9b03b361b66c1d8eb01cd9b1ce360e6cd8e71b039acd9b06d6b0366cd8d9c1ce39c371b86e3701b39c73839c7386e370dc6e01b3671b38399cc6e370dc6e036cd86cd8d9b1b3800
  decide +kernel

theorem part_llrrrrrl : start.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e36366c36ccd986cd9b1b3607668dcce606d99b0d6ce36703ad1b66c0366cc6d8db0ec760db1b61b636c06cd9b0db1b61b63b06d8db0db1b601b4e71ce1ce39c0db1d38e70f1c7380738dc371b1b8d836c6d86d8db06cd8d9b0e6c6cd80e6731b38d9b06d8db0db1b60db1b61cd8db00d9b1b36366c1b8db0d9b0e6c7361cd8e6c06cd8d9b1b3836c6e1b361cd8db0e6c6d800
  decide +kernel

theorem part_llrrrrrr : start.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6e370dc6c36738e70e71ce06cd8e71ce1ce39c06cd9b1b360d66cd8d9b01b39c738738e7035a738e70e71ce036cd8d9b06cd9b1b3600d9b361d8ec3b1d836c6d86d8db01b36636c6d8763b06d8db0ec6d806d639c738738e7036c738e70e71ce01ce39c39c738738e7036c6d86d8db06cd8d9b0d9b1b36039c6c738e70e71b81b636c36c6d8366c6cd86cd8e6c0399cc738e70e71ce06d8db0db1b8366c6cd86cd8e6c06cd8dc6e1b8d8371b86e361cd8e6c39b1cd800
  decide +kernel

theorem part_llrrrrr : start.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.r (by decide +kernel) part_llrrrrrl part_llrrrrrr

theorem part_llrrrr : start.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r (by decide +kernel) part_llrrrrl part_llrrrrr

theorem part_llrrr : start.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r (by decide +kernel) part_llrrrl part_llrrrr

theorem part_llrr : start.l.l.r.r.ok :=
  Work.join start.l.l.r.r (by decide +kernel) part_llrrl part_llrrr

theorem part_llr : start.l.l.r.ok :=
  Work.join start.l.l.r (by decide +kernel) part_llrl part_llrr

theorem part_ll : start.l.l.ok :=
  Work.join start.l.l (by decide +kernel) part_lll part_llr

theorem part_lrllll : start.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrl : start.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrlll : start.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrl : start.l.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab66c6c3b1d8758766c3b03666b474e3b239c0d73363c71e381cce63a71d8e06b6359ad0ed3a03d3689ccd1ec761b63b074e8366c1ad4e672366ccd870366c731ac9d93a3a46cd8e71b0d66b439c7381ad34d9a35a6d18738d8d69394d9b1a982d671b1ce3346b3a39b18d6686b398d9b0d999b04e9a9d93156b533562a366b1a9a9b33156b4a92
  decide +kernel

theorem part_lrlllrrllrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x733a39c366c6cd86cd8369b3986cd8d9b0d9b1b360399c9b39c1b3636364d9b1ad86cd80dc69b8d879353d38686f268354f26e3636636761cc1af279c1ad35b06e839c6c6c74e8d81d366c6cd1ccd983d63b360e9d9b03766c1bb3601b33663666cc06cd8e5366c72d0d9b1ba326b63763b066e881d8e37135d46e868e9d8763b0e70dd81cd74360da7361b34d9b0764d66878e27568eb0e70dc46d8ec39c3b61d86e36366c0f1c7347b0f03a6731b36035b52733347670d96c363c784d99a06a3a6ccd9156cd8d4d9b1a8a8d6cd8e495738de0d933669b361b26c8a92
  decide +kernel

theorem part_lrlllrrllrr : start.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r (by decide +kernel) part_lrlllrrllrrl part_lrlllrrllrrr

theorem part_lrlllrrllr : start.l.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrlllrrllrl part_lrlllrrllrr

theorem part_lrlllrrll : start.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l (by decide +kernel) part_lrlllrrlll part_lrlllrrllr

theorem part_lrlllrrlr : start.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1de293a6d686d1d38ad948a
  decide +kernel

theorem part_lrlllrrl : start.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l (by decide +kernel) part_lrlllrrll part_lrlllrrlr

theorem part_lrlllrrr : start.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b33599ace9c346b5479524a
  decide +kernel

theorem part_lrlllrr : start.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r (by decide +kernel) part_lrlllrrl part_lrlllrrr

theorem part_lrlllr : start.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r (by decide +kernel) part_lrlllrl part_lrlllrr

theorem part_lrlll : start.l.r.l.l.l.ok :=
  Work.join start.l.r.l.l.l (by decide +kernel) part_lrllll part_lrlllr

theorem part_lrllr : start.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d4a
  decide +kernel

theorem part_lrll : start.l.r.l.l.ok :=
  Work.join start.l.r.l.l (by decide +kernel) part_lrlll part_lrllr

theorem part_lrlrll : start.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b5358db2b943b1c3738e361b636c36cd836c9b50d9b1b46c1b6731b436c71b636c1b4e37326d41b3663a06e39c69ce37036cdc1b61b6626d9b0e6ce7036cd31b66c681b535a8d366b646d01b65b24e9ce321aad397258c3b32573a6c7239cd6873686d689ab6535a8d42b5a56a50
  decide +kernel

theorem part_lrlrlrllll : start.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ce62d9724d996cc8d935972c9b4e3670b671b3846cd5a0b65c96b49b32d946a6ab4d99b316cce48d6c1366c6c6d85acd8d89b2ad951ab525b36362d9b1b136566aa35648
  decide +kernel

theorem part_lrlrlrlllrlll : start.l.r.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrlrlllrllrll : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cda70d9b0d9cc6cd836c672366c6cd86cd8d6c1cb0d6cc6d1ba63686ce70d6c69ad8da0d66cce606cd3635a6c1b36355a361b3636c6366c359a60
  decide +kernel

theorem part_lrlrlrlllrllrlr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce36366d1cda1cd8e6c0e6799c8db0366c73639b0d86cec740d673392d91b3586cd5a36c0d9cc6ce61b36366c1ad8da35a740d6cc6cd86b58d9b06d36369b0738d8e6399cc366c6d8f0d8733b1835b1b61ad8dc06d6c6c6d8da0d9cce7036b3358d6c1b66c06b4d9b0da6d8366c6cd836678e361b3a61acd9b0d9b06b4d8d69b03b6368da706e661ad9ad1ad686cd635b0366cd8d9c01ba370dc6c2d9c7384ec761d38738e705b8d8d9b08e5c96b26ccb6643671cc5aa6cd8cb67146ad36715aa06cd8d9b1b361b0ec674c399ccd87336c60d59b2c6cd1b358d680
  decide +kernel

theorem part_lrlrlrlllrllrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrlrlrlllrllrll part_lrlrlrlllrllrlr

theorem part_lrlrlrlllrllrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b39c366e0d9a6b4399371e1b8dc1b4db0da6d8366c6cd81d8e3b31b40e5c96c9ad8cb51b26b2d4db1b1b385ccd2366ad0366c6c6c9b366c367306cd8d4d9ac6b603669b361b361b34d86cad51d4da274e3a370b666c4ec55aa35691cce6399359ac6a0d9cc6a6d26cd8d344
  decide +kernel

theorem part_lrlrlrlllrllr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lrlrlrlllrllrl part_lrlrlrlllrllrr

theorem part_lrlrlrlllrll : start.l.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrlrlrlllrlll part_lrlrlrlllrllr

theorem part_lrlrlrlllrlrl : start.l.r.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrlrlllrlrrll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x78e36366c6d87938366d8366c78e361b368394e6797235ac1b3586ceb1b4366c1b8ce436d7186dd21ad36c39b273906d9a8dcd06b26d66c6c36cd383b3668db06db1d0366cd6364d9ad1b36073c366c69b3a6c36c0366b1b361b3366399b30399c60
  decide +kernel

theorem part_lrlrlrlllrlrrlrll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cec399b1d8ec398371b363b1e1b0366c78f0d86ce9c1ad8f1c6c367303cc71b8da874e8ec761b1d8ec366c6cd806cdb0db0d9b1b360d6cd86b4d8d83b31c753836c761b1db0ed8371b1b360763b0f3879803673873a1b39c39d41b5b1b0db63681ccf1c39e0db1bc0ec761e3c1b637300d9ad8d9b06d9b606cd9b0d9b0d6cd86cd81b399b1d8e360d9ad8d6c0ec761b1d8ec366c6cd81d8e8f31d81e3c363b1d86c39c74e806cd8dc366c6c36d8e1b69c0dd1cf306db0dae701b370d9ba07636763586cec740f1b398d9d300366725b370dc371c27370d8dc70ba71cc6cc6cd8da11b9535b286b953956cd28e6d40
  decide +kernel

theorem part_lrlrlrlllrlrrlrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ec70f4ec0e9c6cd8d8d9b0db1ad86cd81cd9b1b1b3603a7986b6c6d86cd873a366c0e66d8d6c366c3b1b61b3600da6b65a4738736360
  decide +kernel

theorem part_lrlrlrlllrlrrlrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrlrlllrlrrlrll part_lrlrlrlllrlrrlrlr

theorem part_lrlrlrlllrlrrlrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x735b8e1b371b61b36c036d8dcda36c039b46c6e38366c763c39b473606e3c3636c6d86d361e4e06cd8f1e1ce39c0e66c6cd8e6c39c06b4d965b638e48d9b4366d51b80
  decide +kernel

theorem part_lrlrlrlllrlrrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrlrlrlllrlrrlrl part_lrlrlrlllrlrrlrr

theorem part_lrlrlrlllrlrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrlrlrlllrlrrll part_lrlrlrlllrlrrlr

theorem part_lrlrlrlllrlrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x79c3c39b313cc7b1e0738e6c73836c6cd366c366c0355b2e49ad9469b4dca8dc0d9b86ce706cd369a1d389e3c39c6e0d9ad86cdad06da35b0db1ad80d9b1cd8731d9a9c36cc06b8cf18b65c9367196ce632364e596a9cd8d8d98b6731c6d8e11b35a80df3b0781c6b6526d4da8d1b8de835b4ec0d9b1b8399b1b34d9b0e707339c0de45758e8a36ca6d51367196ce39d0d89aad951d20dc6e86c9a9cce9b0d939984
  decide +kernel

theorem part_lrlrlrlllrlrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrlrlrlllrlrrl part_lrlrlrlllrlrrr

theorem part_lrlrlrlllrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrlrlrlllrlrl part_lrlrlrlllrlrr

theorem part_lrlrlrlllrl : start.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrlrlrlllrll part_lrlrlrlllrlr

theorem part_lrlrlrlllrrl : start.l.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x76c35cc7436c6cd86d8c3c726d35b0e436cd9b0733670d6c1b366c3669b360d9b1b361ad981d9b30d69c366cd1acd9b06b98e80d6c6d866cd8d6c26d8e8b6c6d11b34d9b0d66cd83693669b361b3661d2366cd86cd9b05b366c366c340b66c6cd8749b36366c31b36366c2d9b1b3611b34d9b0d9b1b360d99b361b583669b361b3366c1ad68e0d66cd86cd9b06d98e1acd9a366cd0e906cd8d9b0b66c6b6135b1b45ad8e88d9b361b361c9b366c366c26cd6366c2d9b1b36104
  decide +kernel

theorem part_lrlrlrlllrrr : start.l.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b6366c6b1ad83666c6cd8d8d83ad86ccd9b0d6cc1ad8d9ac359b361b6039b278da6d06ab54d5ca39366b9691ce06d36364d9b361ad8d83566ad1b26ce596a366c03669b361ad1b34d9b0d46cd8d35366c69c82d9a6ce1b3631b36363668d691b36366cc35ac70d9b361b3661d21ad8d8d9369b361b360d9ac69b358d6c0d9b1b26cd8d9b06cd335b1d01b34d9b0cd9a6cd84d9b1a69b33484
  decide +kernel

theorem part_lrlrlrlllrr : start.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrlrlrlllrrl part_lrlrlrlllrrr

theorem part_lrlrlrlllr : start.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrlrlrlllrl part_lrlrlrlllrr

theorem part_lrlrlrlll : start.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lrlrlrllll part_lrlrlrlllr

theorem part_lrlrlrllr : start.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6bb1db306d83b61b3761bb0736c39b68035b68c6cd8e73639b06cd99b300ee70dc3713ce1bb1e06cec367601e38f1e0ecd86d99b36076636cd06d36689d9b0dce39c0ecd8e7073366c6cd80d9ac6cd8e5a1b366366c6ccc01e7361b51ae88e5d99b0e6ccd83a9b50d69ad440
  decide +kernel

theorem part_lrlrlrll : start.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l (by decide +kernel) part_lrlrlrlll part_lrlrlrllr

theorem part_lrlrlrlr : start.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b336399c69b6351ad33d11cccd98d9c9a73a708771a5b8e23ce3484d9b1b361e4e8e5d6c2790ed8e2751e71ce1cce84eb63a208d9a6cd86cb9367269ce708d96ce4c3ce3924b5d8b91b2d39cc5d887a761d385b3623ce3b0e6210d5b31d63a8e4bb1d58763846baa751c90
  decide +kernel

theorem part_lrlrlrl : start.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l (by decide +kernel) part_lrlrlrll part_lrlrlrlr

theorem part_lrlrlrrlll : start.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d368d726b4366c6b5360b5a6b1ce2e71365a86cd3566c1366c6d361b36366c16cd8d69b0d66cd08d9e26bc4735b31c36b61d23726da341b2e64d5a8e6c5b363626e2db1c416d36c2d6c6b61366c5b4da2366c6cd8726cd8d9b09b36366c2d9b1b3610da716d29cad46cd8d62d9b1b135b1b45ad8e209ae4d68d9b626bc435a6c6cb99356a0b9c5ce26ad46d8db0b5b1ad84d9c5b4da21acd8da65d29cad410d9b1b361ad685ad68c9acd9a3a2e946b36356a6ad4366c6c2d9b1ab4d61b44d9b1b361acd9b05acd9a3a20
  decide +kernel

theorem part_lrlrlrrllr : start.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1cd9b36371b036b39c7380f1b371b86e3701e366cd8dc6c03ce39c39c7381e3c3c78371b1ce3706d368da6d01d9ce1cce703ce39c1b36366c366c6d3601f1e1b9c1b63703c7871cec39d83a71d63ce03666cd1b4d9a03ce3c7839c6e381e3c3c7839c6e1d8f3839d81b4da366cc6e400
  decide +kernel

theorem part_lrlrlrrll : start.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrlrlrrlll part_lrlrlrrllr

theorem part_lrlrlrrlr : start.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c39c6d38738e704d9b1b361ce39c39c7382366c6cd86cb4e8d699a6d0e9c7b193a826cd8d9b0e71d3a1ce39c10d9b1b4738e70d9cc26cd8d8d9cc6d11b334e71d876384d9b1b1ce39c3673820
  decide +kernel

theorem part_lrlrlrrl : start.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l (by decide +kernel) part_lrlrlrrll part_lrlrlrrlr

theorem part_lrlrlrrr : start.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad34d8d999a762d1b38e361d3a1366c6cd86b4e35cc71a74b439c74e08d666c738e36368e6731b46c39c69ce361cd4e68356ad1e508d99a738ec39c26ae543768e1cdb36366c06f1db076079c761ce0e7871ce39c3b1d836c9b40f29e74506d3935c8db26cd0d5a9ad42d65acc9cd8b69b446b362d99b11ab5356a135c9ad1b4f135c86b535a365cc9ad905ce2e71365b2369b616b635b09b362da6d10d59b1b32d94e5728236ccc6d3646e936d1c86e366c66b638369b61b336981b362d99cc4d99b3216ccd8d3666c4d9b1b3616cd8d9b08d9a6cd86cb91b34da6c350d99b316ccd989b32d9908d9b1ac6b45b34d8c9ab4ab6540
  decide +kernel

theorem part_lrlrlrr : start.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrrl part_lrlrlrrr

theorem part_lrlrlr : start.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r (by decide +kernel) part_lrlrlrl part_lrlrlrr

theorem part_lrlrl : start.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l (by decide +kernel) part_lrlrll part_lrlrlr

theorem part_lrlrr : start.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d99a35b36366c0d6ce343a98
  decide +kernel

theorem part_lrlr : start.l.r.l.r.ok :=
  Work.join start.l.r.l.r (by decide +kernel) part_lrlrl part_lrlrr

theorem part_lrl : start.l.r.l.ok :=
  Work.join start.l.r.l (by decide +kernel) part_lrll part_lrlr

theorem part_lrrllll : start.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72d35a2b54
  decide +kernel

theorem part_lrrlllrlll : start.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d35a8cd692d6a6b5466ab5524
  decide +kernel

theorem part_lrrlllrllrll : start.l.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4d8ecc761d8ec174cec7608d9b1aec742dd2435a9b1d8ec35b18bb1d86c46ad8ec746c5d33620d99aba64da1acd69b41b34e99b16c359b4b640d6ccd61d9b06ccd9b0d6cd81d93ac3b31d9b01b4d8dc71a366c6e633a60eb46ce61d68d9b03666c6ac6b35605d9a3ac35b361d83a67663b0366c73346cd68768d9b0ec61b36356a366b0d9ab51d6209b3366c366cd8369b1b4d83b31d9b06b635b039c731ce1ce350b5b1d86cd8d9b0763b0ec7606cd8e635ad1729ab5046e8dd0d8d99a6cd86cd3474c2e9ad87668c6b61ab535728d842
  decide +kernel

theorem part_lrrlllrllrlr : start.l.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b2e9d1368d6c96cb4935a9ad1ad9b0ecd83666c6b60ba5ad883a745d3b09ad1b2d3668a6ae9d135a8d99b1ad86cd8d9b05ad8c8365ad26cb650d5b36361b363366c1b1b2b65496cd8d8d635a69ac36a371c492
  decide +kernel

theorem part_lrrlllrllrl : start.l.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrlllrllrll part_lrrlllrllrlr

theorem part_lrrlllrllrr : start.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4d68d8d749366b1b46aec9d135a0d5b26d1d92d6c926b4d68eb31d985ad9b0ecd8274bb240d6c9b2d690e9db186c6ad9496ad9b1b0d9a66cd8363656ca492da6c6b535a1b335a6d06d363a57663b09aba64366c6b535a06b698ecc359ad361ada6c0763a366cd8766c0b65d93b08e9c6ce1b39c1b36366c366c6cd816b98d6c66cd8235d8e85b49b63c366c6cd86ccd9b02f38761b3366c35b36043b4d87587666b0ecd81d33b27581b36369b0d9b1b360da6c6f23346cd8e9720d9b1b1b361b33635b0174bb34760dd30d9b1b361b36366c1b3635a366c6b41acd8d9b0d99b360d9b1ad1b36360235a6b46b46cd6c9d982d91d35b22e9d684da4d96c9ad9b06ccd3669b05b5a204
  decide +kernel

theorem part_lrrlllrllr : start.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrlllrllrl part_lrrlllrllrr

theorem part_lrrlllrll : start.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrlllrlll part_lrrlllrllr

theorem part_lrrlllrlr : start.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad4d6a2eb1d6135a4d96b49b335a6c1ad33653669b2d05d3a235a9d45d63a26c9ad2d94d99ae98b50d95b29ab3a746c5b20b643a745b26ad1acd9b1b30d9a6b4d9a0b5b346b359b04ec9ad66174eb0874e8b53568d9a6cb4d686b365b26ad416b35a6b0d9ab4d426b598ea8bac761035a5aa6b6359686ad5356cb40
  decide +kernel

theorem part_lrrlllrl : start.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrlllrll part_lrrlllrlr

theorem part_lrrlllrr : start.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cb4d3ad3b05c8dd16e89b26b64ecc365b26b69b02d90d69ad1ed0b939686cb4d68eb1ad99a16eb09ba8b640da71a9ad8d61ad34d4d6c6cb40eb45c9a9d2e4d686b4f3835b19ad26d335a6d037439c726b4da3944bb1c6b69b0ecd81aec9d0738e70d9b836a6b4762e46d368e97620e667386d36363a5a046b34d96d490
  decide +kernel

theorem part_lrrlllr : start.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r (by decide +kernel) part_lrrlllrl part_lrrlllrr

theorem part_lrrlll : start.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.l.l.l (by decide +kernel) part_lrrllll part_lrrlllr

theorem part_lrrllr : start.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4b64d5b235a66cd8d686b366c6835a635a6b46c6b4d86b4d68d8d69b06ac35a99ad6269acd8d3569a35ac8d0d69a6cd8d6c1acd9b1b06cd8da366c6cd83666cd8d81b36368d9b4c6cd81b36366c369b46d360d9b1b361ad35a35a6c0d9b1b361b4d8d9b06cd8d9b0d69ad1b36035a69b3631b3366c46cd8d8d9b1cd83699b3636806b58cd9ac635b4c35a6c6b4d68d9b06b5a61ad36359ac6cd835ac1ad64cd9b4c74035a6b635b06cd1b66c8db43661ae934d99a0
  decide +kernel

theorem part_lrrll : start.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.l (by decide +kernel) part_lrrlll part_lrrllr

theorem part_lrrlr : start.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6af38ce61e71b1ce3981d6879c71c8c366c6e71b1ce360d738e70e66c0ecd986b671b380ecd8d98766c6cc1d98ecd80356b537339c0db0db661d40d5d963b3360ec3b18750
  decide +kernel

theorem part_lrrl : start.l.r.r.l.ok :=
  Work.join start.l.r.r.l (by decide +kernel) part_lrrll part_lrrlr

theorem part_lrrrlllllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b38dc786c763b0d8366cd8ec71b035a6b36686d35b3035d8ec363a5d8ec075b1b41b34d9b1b360d66cd8d9b00d9b1b361b539c6c1b36366c3a6d906cd8d9b0e70db361b81b36366c3b1c738366c6cd873398e6730366c731b361b36366c39b00d66c6cd0d6b35b0766c1b4d6b0d9ad0769a3b0d6cd35b0759b406cd8d9b0e74366c6cd873837386d0d9b1b361b58d9b06cd8d9b0d9a1b36366c39b0db361ce01b343c786c7368e6d0e706d36366c3635b1b1ad6361b06acd63568738d8db1b61cc366c6d36366c360d90
  decide +kernel
