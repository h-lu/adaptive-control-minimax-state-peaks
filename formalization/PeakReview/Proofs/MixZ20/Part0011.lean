module

public import PeakReview.Proofs.MixZ20.Part0010

/-! Mixed root zero, proposed leaf ranks 18574816 through 18597052. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlllllrrrlllrrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cecc6b3366c1ad35cc35726b461ace74e8366cdb31b67007635a6c3b361c37c706ce74e803b361d66c1d66c366d81cd9e3701d9a3b343acd8767380db5a06ad38d9366d1c723c71ce1d3a360ea7647386cd8d9b01b4e39c74e879c3ce0eb1d611ce3a746837271b39c371b874e239c74e8d00d6a74d6c275ac1ba6ba43c1ae5a6cd18e9b5a2366ba635a1dd01e53a6b60f0dcdc863a67386cd9b074db461b9ba37036dc80d6c669ac6f0e9c3a761c3b1b306d363636935ac6723c6e1ce1da3b0d86e8e743a761c0399d3a3c638733a71d38c700
  decide +kernel

theorem part_llrlllllrrrlllrrlrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e6b438d37366c1d6c1d688d6b1b361cce6361d6b0d6b470768d698ea6e06cd99cc35b3630e9ad1ad35a1ad339b1b80d9ac6b4c7339a356cc6cd8039b271cd8dc4ee06cd938d99ad279b00d69b1b3706b4d8dc61b5a38d6c7186d66b435a71ad83a9d3606b4d8dc738359a6cd8d835a6cd86e1ad366c35b0d839ae4d7306cda6d1ce078e3569b46e01ad358e59a35b19a6ccd0d6e31ac6ccd3961ae718d8d699a6b01ad35ac35b1ad580
  decide +kernel

theorem part_llrlllllrrrlllrrlrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6f60e6d9a6cd80f2d0e7663b360783669b1ac6b4db0d9b0d9b1b07363661d3b30e9d90d99a839c7386d368dc4736368738e70d69ad1b36235a6b46e3641ce39c369b1cc8d9b1b439c7386b3636646cd8e66c80ecd8d9c366c7381d6c6cd87381ccda6d1b4d6c0d6d368d81d9b343b36360e738e706b69b46e01d99b31cce60ecd366366835b3635b1b3606b5b1ad87380ed61e787381d9a6c3b6370e6c01d938d726c359a6cc6cdb0e3643b31d1b9b18e8753ce30e9c072f18e678c3569ab351ab53566b00
  decide +kernel

theorem part_llrlllllrrrlllrrlrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlllllrrrlllrrlrrl part_llrlllllrrrlllrrlrrr

theorem part_llrlllllrrrlllrrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlllllrrrlllrrlrl part_llrlllllrrrlllrrlrr

theorem part_llrlllllrrrlllrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlllllrrrlllrrll part_llrlllllrrrlllrrlr

theorem part_llrlllllrrrlllrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b76d6c6cd80eb1ce71ce80f99b07acd603db3636607373a39d01eb1ac03d69b37035ce075d309b6cdc7381e3c3c780fab4397880d98dbeccd81cf4e39c07a1f3343799cc0e06db39c7381e3c3c780fb0f1720db738e60f1e1e3c07a6c0760
  decide +kernel

theorem part_llrlllllrrrlllrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlllllrrrlllrrl part_llrlllllrrrlllrrr

theorem part_llrlllllrrrlllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlllllrrrlllrl part_llrlllllrrrlllrr

theorem part_llrlllllrrrlll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlllllrrrllll part_llrlllllrrrlllr

theorem part_llrlllllrrrllrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb93972356ad1acd9686d8dac236d0f19da31e8cdb91c1b4b4e725c8e6969d8e718ce4359acd1ab4d59a1873a39b473620e5e8c72f461acd968d69b4b436b1b5a1873686da38dc6e39c470dcdc471cd8e6d1b3688e0e6e31726e70d9b470cd91dc39b1c2e4db4da1b4d6b0e6c19b621ab34d9669ab0e599a9cd8b4d4d6683a6d0369b46d35a369b440d66b46b4d5a19ce26a6ad4d5b234d46acd3599b0d59a6e2d34d835a6b4366b1b3586369b619365a9b2d646d3689ce286b4d59a35a6b3360e39d13c5356c9ab646e26a39669b1cd8b4d4d9a1ce2d35366366d16cc7331cd3506b4d721acd68d69ab3431ad6366ad0cd1b2d993665b388d6c6b58639b4581ad8d6c0
  decide +kernel

theorem part_llrlllllrrrllrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b362d9368d9b1736389b4366c5b8e26d1b362d9b1ce1371c83a66e4c6e4cd9b2706ad4d669ac3566a6b34d5a0635a6b91cd6c3a6b582366c5b4da366c27363646e362d69ad1b3704d69b1cd886cd8b5a6b46cd84d9b1b2366c5ad35a371b09b363673841ce37138da6d1b8e6c2770366c73709e1ad35a39b46cda13cda0366669ab46cd8ccd63999a1cd8ccd636668d9b19a6ccc738ccd6035a6b41d2e93a5d235ac72d5a1ad58e96ad060
  decide +kernel

theorem part_llrlllllrrrllrlrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8b5368d9b17326d0d9b16c9b46cd8b7193683a5b4c74b6986ad4d66a356a6acd418d69ad1cda39b608dc6e17363627391b4e62ec6d84dc86cd8b66c7384e71c8e71ce16b4d68d9b426b68e41b933c9c366c9c6b639b84e0d669ac72cd35686b34d5a39c666a6ad0369ad072ce9748db1b586b58d6ac10
  decide +kernel

theorem part_llrlllllrrrllrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlllllrrrllrlrl part_llrlllllrrrllrlrr

theorem part_llrlllllrrrllrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlllllrrrllrll part_llrlllllrrrllrlr

theorem part_llrlllllrrrllrrlll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd6366ad0
  decide +kernel

theorem part_llrlllllrrrllrrllrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b366c6cd836e0d9c635b31b35a1b31ad3343ad1d875a386d6c6b60ed0db61c0db3636686d86e631b36366c6cd8366e0d699a1d68ec36b4d9875a0eb1c6d9b0e039d15a9ad4d5a8d93714db1a6a1d3a2cd4d96c9b2d91ce2738a6cda393940d5aa72d39686ad535c9d0758eb0356a732d946ad5396cc61d3b068d9b1b86cc6cb4736334d46cd8d9b43670da71a369b61b1b31b3341ad366c366d0da639b19a366c71cc72c35a6d8d6c1b361ad36361ad8d9b0e6c36639b19a06b369b0d66d353606ad359aa355aa7334d5839d06b4e55a8d5a6cccb54370d0
  decide +kernel

theorem part_llrlllllrrrllrrllrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ab54d66b1b1b26a6cdb0cd350d956a9acd639c364e536c6b61c6e26a0ec760e713c5355a9cd8cd34e5986ab54da6d8669a9b8b4d073873ad09e28
  decide +kernel

theorem part_llrlllllrrrllrrllrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlllllrrrllrrllrll part_llrlllllrrrllrrllrlr

theorem part_llrlllllrrrllrrllrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1aad5366c669a9b8cd34355aa6cd8cd935366c669a83a74371353569ab3586ab536669a6ac1ce1ce26a367361b1b31b3638d3961d9b0ec3b1c367361b1b306cda6b60d8e663669b61b31b3343acd8761d68e1b369b4370dc606ad39b466a6b0dc569ad35a34d4e6681ab5356a356a72cd60e741b56a3569cad439c31b8cd34d66366c6e1c9cb1ce334d439b19a6a6cb4d1b3639b0d98d99a366c669a8359b31acd9835a6ad1ab4d5a870dab46ad568660
  decide +kernel

theorem part_llrlllllrrrllrrllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlllllrrrllrrllrl part_llrlllllrrrllrrllrr

theorem part_llrlllllrrrllrrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlllllrrrllrrlll part_llrlllllrrrllrrllr

theorem part_llrlllllrrrllrrlrllll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b3698da66d3835ac6b35838d6c6cd61cda1ce239b46cda26cd8d8c3671b8e1ccda37306b4d9b0d9a733606e6c1ace668d69ccd8369ad60d69ad873606b4d7235b1b358635b1b3586cd87380da71cd3a1cd93a39b1b41ab3668d669b33581c6b3668d569b3350db1b583a7461b4d68d69ad84d69ad873861ce368dc371b46e0d9b1ce1ccd8e7039b4d68399a73361ccd8e706cd6359a1b36366c369ad0397272e61b366359b30d86b358d59acd0da6b60dc7380366b46e1a6a6e33346b6366b0e6d0e6c70e6c71a366d1b1c9cb06b6366b0e743c4e5366c71a6a359b31ad3986cd61b4d68d86cd636391b635ac39b0e718dc6680e9d1b58dac0
  decide +kernel

theorem part_llrlllllrrrllrrlrlllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cda39b1ad4d6a0dc366cd6c6b606d35a0d69ac6b358d5a9b32d981cda1b6cd8d9d035a6b40d69ae46ad98d5b306cd6359b30d69ad0738e70d69ad1b81c9cb8e670d9b46d368359b46d36c1b38d9c0e9d1d3a1ad4d5b2369ad80f11cb939730d99b346cd36683669b346b34d6686b6356d039d1d3a1ad4d5a8da6b40e4e667631b4e8da741b4db0db1d83671b4e81d3a3a798356c9b2d91ad6366b01b70c0
  decide +kernel

theorem part_llrlllllrrrllrrlrlll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlllllrrrllrrlrllll part_llrlllllrrrllrrlrlllr

theorem part_llrlllllrrrllrrlrllrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ae635b30d6ad1ad5a0
  decide +kernel

theorem part_llrlllllrrrllrrlrllrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd639c3a744d94d9ac6b35874e86e2738a36cd6359ad0e6d06e711b3358d68d69b361b835a6c720d66a6c763b0c6cb1ad3668d69cc36c6d0e7139d1475a6cd1ad4e66c1b636c0f388d66a6b46cd8d66b0e741ad3639c40
  decide +kernel

theorem part_llrlllllrrrllrrlrllrlrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738e70e713a6731cc8d731bb06cd69a366ad0366c6a6b351b56a36b0e7039c6b478ec39c1ce35a3c9d9a073358e71cc399b34763b01b6c6d81ad4e99cc366a75a38366b46b3983b1d860f638f0f3878359b4738e61b39a371cc0759ab4738d61b3568e71ce06b4d9a35a6cd01b8e37139c6c7388d69ae46ccda63699b4e039c69cc9acd46b335a6c35a69ad368366c6cd600
  decide +kernel

theorem part_llrlllllrrrllrrlrllrlrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8ec39c3b1d87383a6731d339835b31ad986cd66366b4d0399b1ccd86b3587563ab0c3671ad1ce361b38d68f1d86e06cd399a399ac733606da6d81ad399a35a9d3360db1ad60e9d860dd8e3c70ec71e3835a6c6cd86b368d9b01b59a9b3586b358e71ac1b358d66b4073a3c39c7839c6c738d8369ad1b3636730399b1ce346b3586b358d66b30da6b600
  decide +kernel

theorem part_llrlllllrrrllrrlrllrlrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlllllrrrllrrlrllrlrrl part_llrlllllrrrllrrlrllrlrrr

theorem part_llrlllllrrrllrrlrllrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlllllrrrllrrlrllrlrl part_llrlllllrrrllrrlrllrlrr

theorem part_llrlllllrrrllrrlrllrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlllllrrrllrrlrllrll part_llrlllllrrrllrrlrllrlr

theorem part_llrlllllrrrllrrlrllrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1bc6726cb64e678e1ccf1c0396731acd366c69b47334da03f8e38ec606dd3a3c9c036b65733c70e679c01b34d9cd8d37239b1a6e407e6683f2679300dcce63c71d81b669b361b4d8d9b01b59a6b361b336366c0dad8d9b01b3363669b43666cc6b6366c0d9a69b34d1b36366cc1acd6369b40758ecd0eccd91d68399cc6b66c6cd81ab59b31b335a0d6b6366807c71e1e38e0eb4d8da369b1b03b34d8d9a3666c6cd0766c6cd039a6d1ce4f21accd663666cc6ccd981b34d3669a3666cc6ccd9b0359ac6d8d6b00d75a1cb4ece369c0765b23ad0eb4d8d69b075a6cc01d3a3a746e238d69ad1ad36730d6c6cd846e6e03a7474e8e711e1cb939730e6731cce61b358d66b08d9b8da6b400
  decide +kernel

theorem part_llrlllllrrrllrrlrllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlllllrrrllrrlrllrl part_llrlllllrrrllrrlrllrr

theorem part_llrlllllrrrllrrlrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlllllrrrllrrlrlll part_llrlllllrrrllrrlrllr

theorem part_llrlllllrrrllrrlrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x72db35a6b418e5b9d1ad4d6a0c374e869ce3466d35a35a6ad435a6b51ce0d9b1cd8c346e9d0d39c68cd69ae91ab64d96c86b64d6b30e9d06e39c369ad1b81a0d569ad8d6c369b60ce714dce26a1aad35b4c6b6986d636ac19ce326e744d41ae55aa366e2ad5070
  decide +kernel

theorem part_llrlllllrrrllrrlrlrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d38cae7194d6a733586b3986cd9a366cd0738c758e8dc26acd5a6b0d59ab4d6836ac6d5a0ce9d190d95ce329ad8db0d731b439c639998d66b4d686b35a6b41b56a36ad50674ec320d59d3b0cae7151ab3a9d195ce8ca0d8
  decide +kernel

theorem part_llrlllllrrrllrrlrlrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6f237835cc6c6d68dac239ba9d03ce1e1ec386ce3c783a760d9a6cd1b361b36358d9b074da06b935e30e5c9af11b32d9a4d996cd3620399cce9c47339d3a07333785b34d9b0d9cd83a740d78c71af135e30d996cd8d89b32d9b1b100d66cd361b399b066d636b431ce2d1ab664d5ac8ec7618e7146cd8d6c368d9b1ad86d0f2790d999b3346b58d9ad03666c6cb61d63ac1b3630d996cc9b38b6711b3635a6b4369b606cd6359acd0e9d0e9d8606ce66c36c336b46d6863a7168d5b26b64758eb09ce2d0d9b1b46cd8d8793c86b34d66366b46cd681ab6356c3ac6d60e718738e2d9ac4e71c5b35a2359a6b346b34d69b41b636c0d69b3361ad3669b3074e87636c301ae635cc0
  decide +kernel

theorem part_llrlllllrrrllrrlrlrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlllllrrrllrrlrlrrl part_llrlllllrrrllrrlrlrrr

theorem part_llrlllllrrrllrrlrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlllllrrrllrrlrlrl part_llrlllllrrrllrrlrlrr

theorem part_llrlllllrrrllrrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlllllrrrllrrlrll part_llrlllllrrrllrrlrlr

theorem part_llrlllllrrrllrrlrrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cdb3683369b35a6b41b8371b8d69ad071b366b4d6839b0366d1ad35a1b4d68d86cd8dc61c9ad35c8d5b1ab60d6c6cd86cd839c7386d35a370391b4d68d6a6b50d69ad8738371b87368e0e4d7272e86cd8d9b41acd8d66d0d9b81ce8e7435a6b51cda078835b1ad86cd8673638d1cdc4d961b398d99b30d6c6cd60e369ad873873630e6c6cda273638c1b36366cc369ad838d9ad1b86e2371cd89ce330d99b386ce36706b35a359b341d86cd6359ad0d9b4369b46c1b4da369ad84da6d1b86c06cb34d58e6c6726a6cb3439b1c69a9cb346d368dc3718d9639b19a6a07a3a7580
  decide +kernel

theorem part_llrlllllrrrllrrlrrlrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ae635cc36b46d5a0
  decide +kernel

theorem part_llrlllllrrrllrrlrrlrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccd8e70e71b1ce0d6731ad360d69ad1b4d6c0d66c6b361b35874ec30d66cd1acd9b06b635ac1b9c1ad35b0e70e710d96c9ab51ae6399cc366b1acd981ad36366b1acd5a1b3681b3639c399b1ce0d6731ad398371b4d6c0d9cc6b3986cd86d36c3700e71cc738763b0e707334d8e99b06b98d730d6c6b5606b4d8e66c359ac3b1d5861b34d9b0d66b1ce360d9ad1acd9a0dd368366b1acd61b4da1ce886cad4e6731d38f1c1acd9b0d666cd80d5a6acd6a359a6cd435b1b36039c6c6e1d3a3706cd398e9c6c1ce8d6c6b606b4d8e66c359ac35b1b35873600d66cc6c726a6cd8e34d46ccd9b46c35a369ad1b1ce31b3306ccd6370e71365369ad873869ca359ad8d9b0e706cdc46b4d98d68d9b1c35a6680
  decide +kernel

theorem part_llrlllllrrrllrrlrrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrlllllrrrllrrlrrlrll part_llrlllllrrrllrrlrrlrlr

theorem part_llrlllllrrrllrrlrrlrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b34e71c78f0e1b334d9a35a6b9035a6b46b358d5b26cb66036f3398e67301cdb3a369d00d9e3c38f18d9a6c9cb98e67301cb396359ac6b2d636666d01de6761e3380db69d1b4e803569ad35c86b4d6c6cd81ad35b1b3583673606cb9365a35a6cd1b360da6b46cd8736381e5c7330ecd8d9a0eb36359b0766b035c6cc6b4d6c6b606b4d6c6b60d9cd806b4e5c9cce60d69acd8d66b035a6b358d66cd06cda6d80d969b2d86ccd98da6b41b34d668d69ad0d9ac6e03d33987666cc1d66c6cd0eb341cce635a6cd8d9cc0d69b366366cc1b366d006cdc68e39b46d35a39b11e0e7474e8d1c6b4d68d69ad1b3688ee00
  decide +kernel

theorem part_llrlllllrrrllrrlrrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlllllrrrllrrlrrlrl part_llrlllllrrrllrrlrrlrr

theorem part_llrlllllrrrllrrlrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlllllrrrllrrlrrll part_llrlllllrrrllrrlrrlr

theorem part_llrlllllrrrllrrlrrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb761396dce08db1a6cc5b39b0dc6366c68d1b9d0d3718b9b1b4d686cd68d86cd8d9868355a6cda370b53a6a1aad35a6b473616e29b93506b55a8d6ab5418
  decide +kernel

theorem part_llrlllllrrrllrrlrrrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3a32b9c653569b346ad399ac1ad8d6b071d3b0c9b36366b0d9b4339c50e9d195ce329ab5399ac356a73358366b46cd683663b1d619366b31ab35a686d8dac19ce8c839ce2ae54739d195b8a834
  decide +kernel

theorem part_llrlllllrrrllrrlrrrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x74e8e9e435b4c6b6986d636b08dae9d03c9e4793d06d38d9c369c6ce0d66b346b34d9a6c1d3a06d35a366d1ad356a03791bc86b698d6cc36b46d6846dd4ea0798f43cc7839a71b8f06d3c3c781b34d8d9b1ad0d9a6cd1b3635a0e9d035a6b91ad35a356b26b2d9900d9ac6b366174db0c738b1ad4d5a8e713651b33663669ad0da6b43666cc6d36835a6cd1ce8738c356c9ab646cda3706cda370dc41acd9a359b3360b6c6d8639c5a356c9ab6473a2738a3669b1b46cd363686b4d721b336636c6b581acd8d69b0ec75839b186cb64d996cc8d6c6cd8736835a6cd873a1ce301ae635cc0
  decide +kernel

theorem part_llrlllllrrrllrrlrrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlllllrrrllrrlrrrrl part_llrlllllrrrllrrlrrrrr

theorem part_llrlllllrrrllrrlrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlllllrrrllrrlrrrl part_llrlllllrrrllrrlrrrr

theorem part_llrlllllrrrllrrlrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlllllrrrllrrlrrl part_llrlllllrrrllrrlrrr

theorem part_llrlllllrrrllrrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlllllrrrllrrlrl part_llrlllllrrrllrrlrr

theorem part_llrlllllrrrllrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlllllrrrllrrll part_llrlllllrrrllrrlr

theorem part_llrlllllrrrllrrrllll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b366c6c3b360d66cd8d9b075a6c0d69b4da361d9b06b66c3b36035b31ad986ccd9b0d6c1accd98d6cc3671c9b361adc6072d98d6cc365b361ae60d69b646b66c35ccd00e99b4e1b4ce9c0e71ce1b1b361b3636361b36366c339b198738e636366e0d9b1b1ce30d9b1b361c6d36c39c381b36366c35b0d9b0d9b1b1b8c366c6cd866cd8d8c399cc6c6e3706cd3639b1c1b36366c39c371ce1cc6c06b4d4d9668d726c6ccd350e5a6a6cb4d46b64d8d969ac06da36b40
  decide +kernel

theorem part_llrlllllrrrllrrrlllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cd9b0d99b34d9ac0d69ac6b5368d69ad039dad06cd8d6b36036b361b35a6ccd981acd635a6b46b4d681bb60d66d66b00dad8e1b661cb5b1c35b30764ea36c9b641b669b0db30d5b34d86b5a60e9d1b64ec80dc6e1ce34731ce39c366c6c8d9b06e3639c68e66c39c6c6cd8d91b39a035a6c6cd8d9b0d6c6cd81ad36369b61c1acd9b0d68dc6cda0d9b1b1ce306d9a6cd1b39836cd8d9b0d9b03599b36369b41b3366c701ad36366c6cd86cd8e6c0d9a6b639b0d83666cc6cd1cd8d69ad81b336635a369b460eccd98d99b30766c6cd1b3606ccd9b1acd9b03666b4d9b0d9b006b64d63969a8ecc7646d98e835b26b1b33713961d98e8dad31b901ae4d730dab46d5a80
  decide +kernel

theorem part_llrlllllrrrllrrrlll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlllllrrrllrrrllll part_llrlllllrrrllrrrlllr

theorem part_llrlllllrrrllrrrllrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6366d84f360db1b368c766c0d9b1b36366c2766c1b36366c6cd86c3b3603666c6b472e35872d98d723667386b06d8cd8d99a3666e1cb0da66ce1b33661b339b0e5b00d74c6ba60d9ad1b85a9ccb51b35a36c370d9b1c639c6c5ccc1ad8d6c39c2d4e71b85a8d9b1b361b361ce1b368d8c6cd8db0b6c6606ab53569ab4355aa6cccd4e5681ce0
  decide +kernel

theorem part_llrlllllrrrllrrrllrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c39c339c64d9b1b361ce19ca366c6cd86cd874e8e1b366c370d1b36366c366c36366c6c68366c6cd61cd86738c9b36366c39c337191b363668d9b0da6d1ce0d99b31b1a366c6cd86cd86c6b6366c39c340d56a9b2cd4d999a86ab54d9666cccd40d98
  decide +kernel

theorem part_llrlllllrrrllrrrllrrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a366cd0da6d0d9b1b361b361b9c0e5c9cb91ad366c366c39d039726b46b4d686ccd98d68d9b1b4d6c06b4e5a35a6cd1b361ad35a0366c6cd86cd8d9b06d3686cd8d66b0d9b360dce072e4e5c8d9b1b361b361d3a06b4d68d69ad0d99b31ad1b36366c6cd80e5a72d1b36366c366c35a6b4036c71b3631b3346d339c6366686ccd9b1b0d99b30d99b36386ccd981b363636718d99a366c6c738c6ccd0d99b36361b33991ad8e366c6c366738c036673634e1b3366c69c0
  decide +kernel

theorem part_llrlllllrrrllrrrllrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlllllrrrllrrrllrrl part_llrlllllrrrllrrrllrrr

theorem part_llrlllllrrrllrrrllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlllllrrrllrrrllrl part_llrlllllrrrllrrrllrr

theorem part_llrlllllrrrllrrrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlllllrrrllrrrlll part_llrlllllrrrllrrrllr

theorem part_llrlllllrrrllrrrlrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b6366c63b3683766c39c1d66b40d9b3638769b41ad39cc7360eb4d680e719b31ad1ce398e6c358733636366c6c359cd8c35b1b61b4d686ccd81cccd98d6cc3666cd86b4366c6c6ccd86b9c61b363670da6d0d67300e99b4c74cda70369b61b1b86e331b8d8b586cd8d9c35a366c366c6c68d6c6cd86738cc1b8e70d8e70e6c71a39b1ce16e330e71ce1b1b361b36363986cd8d9b0cd9b1b181acd35635a6a73334359a6b346b4d636666a06cdc0
  decide +kernel

theorem part_llrlllllrrrllrrrlrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b366c3666cd9b035a6b46cd8d8da6b40eb46d9b3606b358e69ad35b00d9b361b3369b3606b4d68d9b1b1b4d681d8eb5a0d66c6b35a6b4035b31b91cccd9c636cc1b6636c8d666cd8d86b9981b698db30d9ccc6b660ec9d1acd9a636cc0366c6c71b3639c68dc1b36371a36366e1cd8e46ce035a6c6cd8dc1b4e37186cd8d8d8d9b19a1ad69ad86d360d6cd8c366c6c6ce6c1ad3639c606b4d8d69ad1b360d69b1cda30d9b1b1b61b363639835ad8d9b0dc6e06b66b46c1ad3639c6cda0d669b36301ad33598ec9c6b4e0d726a6b4d47663a35c9c06b935c8eb1d580
  decide +kernel

theorem part_llrlllllrrrllrrrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlllllrrrllrrrlrll part_llrlllllrrrllrrrlrlr
