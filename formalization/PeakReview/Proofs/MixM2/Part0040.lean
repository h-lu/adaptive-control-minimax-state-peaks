module

public import PeakReview.Proofs.MixM2.Part0039

/-! Mixed root 2, leaves 704573 through 722235 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlrrllrlrrl : start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3363761b363b0366c6ec0d9a6cd0e9ccc73b1c474d998d99b398e708733732399b6641ad83ce1dc1ce38d9873ce0dc738c1b34d9a1b9c4d8e719b36366c26e9b610dce26d1b2d9b1b84e5ad8d6c20e0e9d8763b07639c1cec39c1acd873658d999b3636239a9b2cd9b10e71cd998738e70387636c3760ece1ad879c369c6c0ec761cda1d8e3cc6cc0d69ad0d9b1b1c6cd8d9b09b636c2d9b1b3611b33633666cc4d9b1b3616ccd9886cccd9b1b135b1b19b36366c236666c6cd8d8cd96060
  decide +kernel

theorem part_llrlrlrlrrllrlrrr : start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e6c3ce0e6c761ce38399e706cd8f30e71d0359ac6b4d60ec6e89b1ce38d6c6cd84e74db08763b1c639ce88e66c6cd8e70c738d8d6c6cd841c3c66ccf36079c38e719b06cd686cd8db89b4366c73a6b6136e20c3b1b61d8db0766c35b0ecd86ce381d8eb60ec6d83ac761d9b0d6c06ad686ccd8cd9b1b36136c6b616cd366c2366c5b3626cd8d9b0b5b10d971ccd89b363638d9b1b3611ab3669366c5b3366209b363c39b18ec738c73710e6d86cd8ec1d9b0d9b1c3ae1ce3035ac39d16b6689b2d91b36366c2e4dad1686d8d6c2d9b1b36139b45acd9b08d9b1b3616ad989b36366c2da410
  decide +kernel

theorem part_llrlrlrlrrllrlrr : start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrlrlrrllrlrrl part_llrlrlrlrrllrlrrr

theorem part_llrlrlrlrrllrlr : start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlrlrlrrllrlrl part_llrlrlrlrrllrlrr

theorem part_llrlrlrlrrllrl : start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.l.r.l (by decide +kernel) part_llrlrlrlrrllrll part_llrlrlrlrrllrlr

theorem part_llrlrlrlrrllrrl : start.l.l.r.l.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cd356ccd88d9ab643b1b51b60b5969b52c6b3946d35a5c8da6c13a6d873616b34d69b09b36399b30b56b311acd8b693669acd85b21ce2cda66cc4e71b361cd85ad363669ac2356b49b3358b5a905b2cd4d68d6cc5a6cb1ab508d9ac6cd86cd85ad2d49b2cda5a366a3566b4b46cd82d6b490e71b1c9b1b5363649cd4e7166d8d36688da9aad690dc6e54739d038d9a5b26ad662e46b4d61b4d66c5a399b04738ad59366ac6cd873a3a16b4cd9882
  decide +kernel

theorem part_llrlrlrlrrllrrr : start.l.l.r.l.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e3d0b5a6d1b360eb1d8f074e1d3a3c1b2d9836746cc73b30d66c766c06ce639d981ad35a366d075b0e5c3b1d8e30ec6a9ad8d9c6c43ac761d8e66c1d38ec6cb035a835b4cd8733639c387663b1da0ec76c0e9d61bb035a66c39a9ab366c4735356b48733c6a8d9cd4183b3361ad9a1cf0cd99b30e9d3874ec1b8d86cd81d9a3ac3c56cd8738e70e783680c
  decide +kernel

theorem part_llrlrlrlrrllrr : start.l.l.r.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrlrlrrllrrl part_llrlrlrlrrllrrr

theorem part_llrlrlrlrrllr : start.l.l.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrlrlrrllrl part_llrlrlrlrrllrr

theorem part_llrlrlrlrrll : start.l.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrlrlrrlll part_llrlrlrlrrllr

theorem part_llrlrlrlrrlrll : start.l.l.r.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b9363969b0d96d689b91b4b64e582d69ac72b535a13671b346cd8d9b05acd6688d9a6cb365872d358e7166e2c16b5926b4e56a35a6cb36582da43666cd8d9b09b2dad11acb56cc4db16c86d8d9b13671b36366c2366cd89accd5b34416d4b3658d5a8d9a6cd85a6ad98b1b4b39609b9363966c3666d689b91b62d93960b569ac6cb35356846cb64e5a3659d38b436c9b2d91b39960b5a66b531359ac73a2d37161b2cd639c5a9d8eb42d416ad6620b5696d2b94c4
  decide +kernel

theorem part_llrlrlrlrrlrlr : start.l.l.r.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7339b32366d64399e31b60b659b4b1ab51b4d968d9ac1365b363626cb6b446cb56c4da5b21b36693666cd8d988db326cb56c416cb3535a35cc59b4b1cad42366d1b361b3616b4b5a626cb64e5a3566cb0db26cb646cd5a0b55ad24399b1ce19b368d9b0d9b09d8d371b362399b66c43a71d8d1cda0cd9969b2d9a2c6cb36586b64d9a5c8d9b2c11ce32d699ac4d9b646cd86d8d85ad335a620b695ca66b2d698ad6b2535684
  decide +kernel

theorem part_llrlrlrlrrlrl : start.l.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrlrlrrlrll part_llrlrlrlrrlrlr

theorem part_llrlrlrlrrlrrl : start.l.l.r.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7b86396cee038d9b1b361b36366c13d19ccd98d9c6cd823719c6cd9873633718db89b05b3639668e5c9b1b62ce58273398e71b3382d69ac6cd35a10ee1c6e3361e70ee0e9c71b8c1ab6686cd8db26d0e66c6e6d136c827b8635b9b0ee0368d9b1b361b36369b04738e6c63c7389b710ec761b3638768d9c63b1ce20e39c5b49cb91ad366c2d36b4586d8d6c2d99b344e745ad62366c6cd85b49b36366c2e413719c6cd9873633718e6e26c19b3639668d9726d1b5a2d396082d69a6b4d6859b54b1b52b946b34d5a37169cb1b4b3942da4d69a9b34d685a35a66ad35a166b56284
  decide +kernel

theorem part_llrlrlrlrrlrrrl : start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e8b93658d96728d6c6cd85b49ce8b91ad92d36960b5ac9359a6b46cb358e59a85c8d5a6a6cb3535a166ab5a68b0d9b16cb6689ad8d9b0b6a46b4b64d5b31721ab59b13a71ce16b335a688d6c9b362d905cad35369672c6ad09d36c2e4d968d6a59b2c366c6cd85ad49d35b0b646ccd9a2e4d6b1682d56b4d446cb3658d5a8da6cb46cd42da4e569ad1b2ce58d5a1682
  decide +kernel

theorem part_llrlrlrlrrlrrrrl : start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrlrlrrlrrrrrl : start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3b0dc783666cd8763b40d9d6c1d3ac0d69ad1ad35a0ed1ac7639c4735359b3621d63c3b472c399e3507439b3661e706cd63b0e9c706cec36b3583666c75b06cd63b01ad3535a6b41e3c4d8d99b635b09b9d10ec74e31d8dc46b371b139c66b6366c20c3b1d8f0763b074ec3c1aad6986d356cd2366b64367351b6827636c39e0ed1ac7636643ac761d8db07638eb61ae036a8d9b16ccd989d35b0b66cc46cd8b69366c6cd85b21acd9b1366c5b3366c2356c9b362d6c410
  decide +kernel

theorem part_llrlrlrlrrlrrrrrr : start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce6b0f38366b1c74e30d9c7366b06cd8ec366b1e03596b4d439c9b1cba6b6136e21d8e7139c8d9b36272da6b6104ec66ccd879c3b0e9c71b8c1b546cd8dc9b0d9b1b744db208f1c7387634ec7321d8e3b1b0ec71d8d071b38b5a939b616b48d696c9b38d9c2d0d6b49b362d66cc46b64d9b16c826ce6c639ce26dc439c6c7639939ce20cdc5b272d1acd9a2cd961d35b0b5ac4dc5b48d9b1b361726b4d9b0b410
  decide +kernel

theorem part_llrlrlrlrrlrrrrr : start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrlrrlrrrrrl part_llrlrlrlrrlrrrrrr

theorem part_llrlrlrlrrlrrrr : start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlrlrrlrrrrl part_llrlrlrlrrlrrrrr

theorem part_llrlrlrlrrlrrr : start.l.l.r.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrlrlrrlrrrl part_llrlrlrlrrlrrrr

theorem part_llrlrlrlrrlrr : start.l.l.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrlrlrrlrrl part_llrlrlrlrrlrrr

theorem part_llrlrlrlrrlr : start.l.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlrrlrl part_llrlrlrlrrlrr

theorem part_llrlrlrlrrl : start.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlrrll part_llrlrlrlrrlr

theorem part_llrlrlrlrrrllllll : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e9c73878f03f11f5819ce3ac663a8e738740d799b0e71635b33661cd8d9b0d9b0d0e758c6b366c60e9e1e66c39c661e38f1d01bcce8e703e370e781ec3c3e0e66b19ccd98e80e9aead07671ce0dc71ce1e80e6e71c6ce39c07c4f275a3ad00d9b19a9acd8b51b2a764cda6a35a80f38e8f1c1e3d0f83d078fa0ce71accc75a1ce39c3ad03d61d991bb2d0ecb621da6b07ac3b6643d3681ac0
  decide +kernel

theorem part_llrlrlrlrrrlllllrl : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6fa0b99acc73398738e70eb40f47546eb43ad21ce3a9c1ea3b590eda06a3a766c36b36607d83b8c6e33b01ecd837b3601ad3353696a366ab435666b4cd46b350738e3d0ecb646366c6b46d8da1b1b368c3ce199e7434d943765a1d9691ce363b50d5ad48759a0d5a90
  decide +kernel

theorem part_llrlrlrlrrrlllllrrl : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38ddc786ce700e9ee303671b34d9b06ccd6366c6cd0c74ec36a35a6cd847336368d99acc4d69b361c6d486b66c6cc36c7361cd868dc71b34d9b06ccd6366c6cd0d0d66cd33631cce634d99acc40db36366c36c73607c38dc6c3e61b9c0d9a6b1acd8d07366c6ccd98399ce1ce36706b34d69b01b8b669ac6cd8c39a6d1b347398ec1b237386e1b34d66c1b34d68da6c6b43641f1b87383e1e1c73358ce6731c0db36366c3c6c6cd81f0e371b0f661b9c0d9a6a6b36340ece39c1ce39c386e336699b3638399b1d1ce63b06c81ab598b4da94d56a35a66c5a9b33598b46cb9320
  decide +kernel

theorem part_llrlrlrlrrrlllllrrr : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6bb361ac6d9b1b360db1b61ce1c1ce658d6b61cd336621d38f3361b8b0e71ce66603d9c73079c783c78673358ce673181cdd60ecce61ce39c381bcce39c0e9aeb3a01b3633662d35a66cd316a366a8d9999b362d1c0
  decide +kernel

theorem part_llrlrlrlrrrlllllrr : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrlrlrrrlllllrrl part_llrlrlrlrrrlllllrrr

theorem part_llrlrlrlrrrlllllr : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrlrlrrrlllllrl part_llrlrlrlrrrlllllrr

theorem part_llrlrlrlrrrlllll : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrlrlrrrllllll part_llrlrlrlrrrlllllr

theorem part_llrlrlrlrrrllllr : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e7ce1e6c06f980daf7187766c07f20736738e70e6c7303bc3e07c3c3da1f40ecd8766c03e71ce06f89d9b1b36000e7f88fb380c0
  decide +kernel

theorem part_llrlrlrlrrrllll : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrlrlrrrlllll part_llrlrlrlrrrllllr

theorem part_llrlrlrlrrrlllr : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3bb360dd9b03d1e81b38ecd87703b1cd86d66cc6b580d9d9b0ecd81d9b1cce63673003a7c866dd9a1b87c3c1d69ad8399b4e0f38e706e38d83b346e6d079c36c00f766c1bb3607a3d01f7583b0fa1e00
  decide +kernel

theorem part_llrlrlrlrrrlll : start.l.l.r.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrlrlrrrllll part_llrlrlrlrrrlllr

theorem part_llrlrlrlrrrllr : start.l.l.r.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d3771b878f03d1f05b8d8f1c399699cc738e80ee38f1c1e3c339c0f9c7461f00
  decide +kernel

theorem part_llrlrlrlrrrll : start.l.l.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrrrlll part_llrlrlrlrrrllr

theorem part_llrlrlrlrrrlrlllll : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7b31e666cd36607663b3366c07cc8f640f47e21766c39998e719ab661b363636630e71cce3383a71d9b0e6661ce39d00dd9cc6e0e66b363669ac0eb6366c1d8f0d99b3603b36398738e356c1ccd9b1b360e6738738e6c1b40ecc766c6c6cc1d9cc73b0399acd8d9a6c07663b360ecd8e61ce39c366c01edcc3e03db361b66c03a6f1b46ce61b307b1cd87383e87c1b4d8d66c39a6d1b35803de361bc07c4dcce3999b38039c6cd86d8e6c1b46cd368d9b1b09b3670e66cd833599ad3511b3636366c63394d9a6d1b363685ca1ce38d9b0d9b1b1b6318d9b1b361cd8d9b06d1b34d68d9b1a23666c66d1b363366c6336500
  decide +kernel

theorem part_llrlrlrlrrrlrllllr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x763ccdc66e3700e7b883f61e0ecd68d9b340f98f381d9a733580ed8d8d9a1e2d66cc1ad69ac6cd8d6836cd86d86d40e9db1b81f38783ce3668e71b3601d3b360ecd8d9a3661e33666c00ee1c7638ece6399b3603d1e9ad8079c3cec0e679c6cd873607638ecd9c3671b36007d3b075ac1dc3c1d8e3669acd8366cd86cd9b070e9d86d46b6366cc21ece1d9b03b353669ad03d8dcc1d5b340e66cd358d9b1b341b366c36d835ac1d8f0d9a6b358366cd86e366c1c00
  decide +kernel

theorem part_llrlrlrlrrrlrllll : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlrlrrrlrlllll part_llrlrlrlrrrlrllllr

theorem part_llrlrlrlrrrlrlllrll : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ae3b87a38738e1ce356cc35b1b3984db1b68876c6b60ec786ad9a0ee1e8da0e66cd8d9b07339c399ce0e1ce356cd0d6c6ce6180fb1d981fa075b31ccd9c0f387c706ccd6366c6cd03d3b074f30d69b3601f66c3cd80fb1d980f636c39c1f0f8366c6cd86d36399b01d731ccd9c0f386f1c1b3358d9b1b3401d35b0b64d968d5acc59b28d9b3873366c19aad69a274d730b691ad363669b0b94d5acd1680
  decide +kernel

theorem part_llrlrlrlrrrlrlllrlr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1bb36361cb669acd81db1ad83b1c6ad9a0766c6c3719b50d9b34d9b07339c3a6d8381d93b4d8d983b3637073366c6b4d80ec9d9b0766c6c39c66b6600fc781f9b0f3601ced8e6c39c0f36c3707c3c366c6cd86d36366c01fb0f03a79b47361cd80738d9b0e6c38d69a9b34d684d9b31ccd9b05aad69a2366c6d1b316a6b4d4d9a6d0b50e719ad61b36363662738d9b0ec6d838d69b1b363611cccce366c6c6d8c5a80
  decide +kernel

theorem part_llrlrlrlrrrlrlllrl : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlrlrrrlrlllrll part_llrlrlrlrrrlrlllrlr

theorem part_llrlrlrlrrrlrlllrr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ec71d9cc7336701e8f4db00e71cbce366c39b03b1c76731ccd9c00fa760ed43b1c36ad9a1d9c3b3609ce368ec79843e63ce07669b3581e9d83b506d66c6cd3583cd8761b439c6b359a1b670db360c03f0e1bd1e9ad81f01e66c73744dc8763c398e71b51d8db309cdd100
  decide +kernel

theorem part_llrlrlrlrrrlrlllr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlrlrrrlrlllrl part_llrlrlrlrrrlrlllrr

theorem part_llrlrlrlrrrlrlll : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrlrlrrrlrllll part_llrlrlrlrrrlrlllr

theorem part_llrlrlrlrrrlrllr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrlrlrrrlrll : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlrlrrrlrlll part_llrlrlrlrrrlrllr

theorem part_llrlrlrlrrrlrlr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b376637660e9e80dbb47707b07663b660ed1dc00d9bb39c1bcce6c0763e600
  decide +kernel

theorem part_llrlrlrlrrrlrl : start.l.l.r.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlrlrrrlrll part_llrlrlrlrrrlrlr

theorem part_llrlrlrlrrrlrr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1afdc6e03e83e4f6c3c0f32759ac0f47a0f8e3c781da6d86d3681d9b1ce1b34d9b03d8786ad635a81f1e0ed8f0db1b603b3639c1ad99cc6b366003bb363983766c0f47a06bb271ce1e3c1ad66c6b35836c6d87361b0f16c7333666cc23acd86e2d87365a00fa76c6e074ecce6061f4e39c300
  decide +kernel

theorem part_llrlrlrlrrrlr : start.l.l.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrlrlrrrlrl part_llrlrlrlrrrlrr

theorem part_llrlrlrlrrrl : start.l.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrlrrrll part_llrlrlrlrrrlr

theorem part_llrlrlrlrrrrllllll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d3b361b66c0ee31e70f17380f6707d80d6969b52d91acdc586b335a5a399ac0e671b361d96c8c73635a366c368d9b11d9a33366e19b287ac3ad18e671c765b230e999d9c3306b439ccd5b3078f1b5077361b839e36a1bc1ce0dd9b0d6cd81ae6c9b4367358e6c839c0736cd35b039c738d5b303b8c6f0ce7077361b60e78e6b06f0738072cd3659b28da5a72c6b4dc581b358d99ad0e36935a6cd85c8da9b19b29d5a4eaa2d4366c6b46d8da1a6cda8c6cd63666b438da479c336536a9b1a6ca0da0
  decide +kernel

theorem part_llrlrlrlrrrrlllllrl : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1bdc1c3717ad8dc0f700e71b589b91b8b93961d3b0da8d69b36139c6d88d69b3619b526e2e40f4d6c1ad8d9cc35a878e74706d8d730d6a3669acd61c3746c6ad988736731b33670399ce1ce36706b34d69b03d35b06b636730da837386e1b34d66c1b34d68da6c6b43647635cc35a8d9a6b358701ab4d4da56a6b40
  decide +kernel

theorem part_llrlrlrlrrrrlllllrr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce3771c6cdc03a7b8c0e71ab6686ccd6366c6cd09d36c36a3669b3611b3638d9a6b36135a6cd866b521b66c6cd8366d873870e71b336686ccd6366c6cd08dad1b4ce627336363669acc40db36366c366d81e38dd86e0f1bb80d9a6b1ad3635681cd9cc6ccd9c0e6738738d9c1acd35a6c072d9a6b1cd8d9a0da9b646cd8739a39b068dd86e1b34d66c1b34d636c9b1ad0da079c70f1e19b358d9a8d9b1836cd8d9b0db1b6078e371b0f46e703669ac6b3635a03cd8e7078d8f1c3878b669ac736366839a6e46cd1e39a366c1b206ad64b3653568d699ad3169ab598b46ad40
  decide +kernel

theorem part_llrlrlrlrrrrlllllr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrlrlrrrrlllllrl part_llrlrlrlrrrrlllllrr

theorem part_llrlrlrlrrrrlllll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrlrlrrrrllllll part_llrlrlrlrrrrlllllr

theorem part_llrlrlrlrrrrllllrl : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e399ab6439c78da0edb0dc1cdb4370e706b6cd86b66c0d9b64da1b369b641b80e6d99b07399ab6607c4f17383b9b0dc1ce73437839c039669b2b946d4b93963659b28366c733586c6d49b33668b6474d8ce53aa75168738d68e68da366c4d9b1b335a1b1b48d66c66a753633941b0f87878ec7660ecd86da6c1b0ee8763b30d81ce3c6d0f836d9b0d6cd81adb26d0d9b539b20e7078ec7660ecd86da6c1b806b4d5a35a6cad41b58b394e9d6166e8b0d99b345c9b62c7653aa2d4ec75916830
  decide +kernel

theorem part_llrlrlrlrrrrllllrr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1bdb41c39c5ed8dc0f740399b589b646d4b64e5874e368d9a6cd84e66d6235a6cd85ad49b62d903ad35b06b636730d6a1d8e9d86c1b635cc356cc3669acd8639d1b1ab6621cd9cc6ccd9c0e66ce1ce371c1acd35a6c0ed35b06b636730d6a0dd86e1acd359b06cd358e6c9b1b34361b635cc356cc3669acd8606ad34e56a6b03e279e06cd8d68dc9b1cb341b938e6d26d0ec74e8d86d1ba36356cc4db4835acc0
  decide +kernel

theorem part_llrlrlrlrrrrllllr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrlrlrrrrllllrl part_llrlrlrlrrrrllllrr

theorem part_llrlrlrlrrrrllll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrlrlrrrrlllll part_llrlrlrlrrrrllllr
