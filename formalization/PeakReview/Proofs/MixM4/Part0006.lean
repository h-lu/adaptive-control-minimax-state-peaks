module

public import PeakReview.Proofs.MixM4.Part0005

/-! Mixed root 4, leaves 117594 through 137463 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce4cf1e1365b2733358dc6e18d99b31b39d0c1ad368d9a6b873b0e783641d988d9bd06cdea0753b2365b38e4d86cb671b3a9d0ec1b036758eb403597664ed09ab64d99b1a369d8d986b366c36c0dacc78d6c9b40db26d38e70d91b59a0d96a6ccd11b3ad1d876c3e0766c6c3b4dce00e6cdc1cec3706ec475a36a6c3b46d381b371b630d6c6c6cd8e7076366c0db39d073a35b1ad83673b00e96ccd98d66c1d68d99b31b366c01d8b936369c726ce34371b86762738cec46cd34d9cc6e0d99b63800
  decide +kernel

theorem part_lllllrrrlrrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrlrrrrrrl part_lllllrrrlrrlrrrrrrr

theorem part_lllllrrrlrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrlrrrrrl part_lllllrrrlrrlrrrrrr

theorem part_lllllrrrlrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrlrrrrl part_lllllrrrlrrlrrrrr

theorem part_lllllrrrlrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrlrrrl part_lllllrrrlrrlrrrr

theorem part_lllllrrrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrlrrl part_lllllrrrlrrlrrr

theorem part_lllllrrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrlrl part_lllllrrrlrrlrr

theorem part_lllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrll part_lllllrrrlrrlr

theorem part_lllllrrrlrrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cdaa39d0d69cd0d6356b26a764c6cb5365a84e74c6c73361ab66c68ec730ec9d983566c3a66c1ab53b266c6c9d9336399a0dab35603a75197533a389d38b4ea67589d63a1b1d2cc0
  decide +kernel

theorem part_lllllrrrlrrrllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cb535a8d69ad0e635acd86b58723b3346d9b306cd63668d69ad0d9b361d6a079968753acd0d669b3435a9d683ab036c669a6d8d8c75a3b43366c6ce1d8e1b0eb475a1b34c75a3c1d80
  decide +kernel

theorem part_lllllrrrlrrrllllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1abad85a6cd368d98d69b1d8e3986b4d8e99cc079c63935a6b1b361b668ea701e99b4c37335606ad99b361b34d83656b35a366c0eca765a03669b63619ae8c766b0ceb461d6c33b18ea674c1b5a36b43b4768336cd8636731ae619ad35a30db1b1da3b419b66c31b6368e69cd0cd9b1b346074cec6366c36cd35a1b1d8d875a3639b06b5a5b233ad1366ab547875a300
  decide +kernel

theorem part_lllllrrrlrrrllllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b333671cc6cce60d9b0d99a6d36366c18da66ab54d686b66c0ecd39986cd86b66c6cd07666c8d98eb3603b36346a76c6b0c6b5a6c3b3606b3665a3ad30d6b2d47980d69b474cd8d9b06b4e3a746d3b01ab366c66cd89b3360d5ad336606cd346cd69ac366cd60d6cb4d61ae5a6b40d986cd8d8d9b1b0da6c6c6d343668d69b1b4d86d3636c6c1b30732d3658d699ad3435b1b61d3b06d35a1d3a3360d5a6b476336363a673160d569acb647336356b0d99a1ad35a359a6b3301acd9b0d8dad136cd86d86d96c8eb40d58da71b1d326ccdb0ea69cc1ac356a6c6cb26cd8d9b166b486ab4d8d964d9b1b32cd6600
  decide +kernel

theorem part_lllllrrrlrrrllllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e53ce1b61cb987638f1d0cd66a6b35a1b638e9d06b4d8db1b01cb70ce969d31d9a07a727350cd9b1b346cd86b4d68d9b0e74738733603a69b1d2e70d938e71cc738d807a718ea3ccc76640ecc9db1d3a1e706ce06ec50
  decide +kernel

theorem part_lllllrrrlrrrllllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrrllllrrrl part_lllllrrrlrrrllllrrrr

theorem part_lllllrrrlrrrllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrllllrrl part_lllllrrrlrrrllllrrr

theorem part_lllllrrrlrrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrllllrl part_lllllrrrlrrrllllrr

theorem part_lllllrrrlrrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrlllll part_lllllrrrlrrrllllr

theorem part_lllllrrrlrrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d99b3346d8c76668ecc1d98ec343574cd8ec760ec69b035728d5d498
  decide +kernel

theorem part_lllllrrrlrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrllll part_lllllrrrlrrrlllr

theorem part_lllllrrrlrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x759b19d48ceb366c3b0d9ab1b6c0ecd8747668ec0765b34383a8b6ce26add174c769c1b381b8b64d68d356a6ad1ad341b363359ac4d6c6c6cb4d968d5a81caeb49365b1b46c6b3989b2cd6365a72d0d6b4d8d80764d4db23b339075335b23ad8369c3559aad4d5a1395e388d9b3358d99b06c6d89b56a29b8e34e64e651cb358d5a8d66d84d5a6b46cd8826ccd3593666c9ab35839c35b2636c9acd3535a875844
  decide +kernel

theorem part_lllllrrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrrlll part_lllllrrrlrrrllr

theorem part_lllllrrrlrrrlrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74e4db1d8c3a9d50d39969a6ad4d8d991ad34d96ca136a66b591aab6691ad3474d239d4c7668ecc1d4d4e9c874e931ccd3998cdb1c73a18ea66ad8c36cb51b1b6363b1c1d68e70e67381d68d8d9b1d8e0eb4731cce700e5d31a9b1b32d6663596cc06b4d968d996d0d69cb46b2da0dad1aba1ad535a80dd2d99a3c26ab59363635a46ea2bb362733b1c1d68cd9ab4d81d5a3a5ad81d3a3b20d5a6b46b4d86b4d68d5a035a66d4c6b5336a61ad1cb53365a9a36272d3a5a35a6b435b4b1d86c6b5a5b0dad8361ad86ccd698d81ad4cea635a99d4c35a365b26a6cb64d46e84e99a73346b4d686b5a66c36b60d635ad3361b5b06b0d9d30da66d31b00
  decide +kernel

theorem part_lllllrrrlrrrlrlllrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5b1b0ccf314db36368671d98cc3b3199d29d98cce960d9ac6cd8733b1c36b60e65cc9ad06b4d8d6c71ab5306b356366c3b1d1d8e86cd9b0732e9935b0366c6c6cd8db0d5a981b8d8ce9d1ce1b30e675a8e06cd8d8d96c9b46acd583666b4b5a0d9b18d9b1b1b2d935a3566ac1b3356a66ad41b3630e6758c0
  decide +kernel

theorem part_lllllrrrlrrrlrlllrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b33663635a6c4d69ad1d38ba71366c359ac0eb471a738d83666b31b1ae4d89ad35a3a7174e31b3986b3581d68e34e71cc0d6a7586cb5a535ad4b40
  decide +kernel

theorem part_lllllrrrlrrrlrlllrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d338e58e99c72c3566a9ab3543a66e386b66c1ad335a761b0e66ce3606b3558d6c761ad98ec06b4cd698e9d0359a9acd46b3586dc3b0d6cd877035a78cec703b1d19d8e8d1cce980ecc67474b1d98ce8e961ab3563566ac1b363366c7686c3666cf0da0d9b1c6b3a361b335c6b40d66672d33472d98dac3666e31ad9a035b19ad631d3681acd4d66b0d66ab435b361db06b66c36d81b363b1d1d8ec0763a34ed8761a3a67638035b3626b66c46b5a4ec8793b23a741ad9ac4d6cd88d6cd89d90db26da4793b206d368d6c66ca372e50d59ab1acd5874cec760dc371474e35b16b6280
  decide +kernel

theorem part_lllllrrrlrrrlrlllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrlrlllrllrll part_lllllrrrlrrrlrlllrllrlr

theorem part_lllllrrrlrrrlrlllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad3359a9acd46b358366c36b4da0d6cd8d9b069d0d699acd4d66a359ac1cd8d86b66c6cd81cb59ab1b360e63b4e035b36361a7691d9b1b0ce1ad9b1b0d63ad8c3b363619d80
  decide +kernel

theorem part_lllllrrrlrrrlrlllrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrlrlllrllrl part_lllllrrrlrrrlrlllrllrr

theorem part_lllllrrrlrrrlrlllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrrlrlllrlll part_lllllrrrlrrrlrlllrllr

theorem part_lllllrrrlrrrlrlllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccdb1ad8398cd73a198d99ab5356a359ac1b361d1ad9b1b360cc35b3638699da70cc6b66c6c34e8eb4d8660ec6d61d33a473a35d21acd4e59ac3569ab354399b636c1d373072da6370366ad46b3586ce70dd0d97638c6d8075a334d749ada474e873a360d9b5a3c06b538e94e9b4752da83568d5b26c6b4d89ad35a39974c9b46ad6078ccd98367380e95a9da6c3339472b53cc6672873a34db1ad87636356c9c1ce35d4835ac6d0e674b6a875c1a6b4d8d96c99aad50d6b4b5a0d61ad80
  decide +kernel

theorem part_lllllrrrlrrrlrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrrlrlllrll part_lllllrrrlrrrlrlllrlr

theorem part_lllllrrrlrrrlrlllrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9936c6c6d68db03ab46c6b5a6c0dce3661aba6b03b36361da391d4ea0d69b1b361ad3535a6b073398d8f1c731d8e39c1ae358d71ac06d8db43b1d81acd6366c335b1b1b2d670d666b306d8d81ad3634d69cb35874d3706ce9c39b035a6b46cd8369b1b31b359b34359b3606cd8d681b334d69b1d3a3a741b3366c0dad1b58763b036669b3619b66c366c366c6c0ecd8e98d986b4d98d9b076c6c6cc366c6b403665a9ad1b32d4d5a1ad35a35a6b40
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8b66c4d9b16cc8d9b1a5b3626b4b590d9a5a9ab46ad35a0
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7533b4c3a67660f9a1b90f46d1ba839999b38c6b98e6c6c3ce8738d81acd3663366c6c6cd8cd0d9a6c675a363666c06cb3365b30e99ad980db2d1d2e86d68e5d06d68e5d0e9d03969d98e86e8dc1b363a61ab4d68d6e1b3876361ad9b0d9b0ecc6b03569ad1cb6c35c396d86b8075a3a7436b474e83a9d31d4e980ea76465ec71a3b1b1d8e0ed6c39b07638e70395b2b998764b669b3603a9b2e47a06b4b535a35a6c35a6b46b41d3b0ccec673365b072d6b0765359b0ea6cd81cecc3760f61e035a6b46b4d86b4d635a6b00d5ae3626d636c363991b32d69b1d3a3a741b3683ac7474e1d4e8e9c074cb66c69aa3b35a35c869b36366359a6b00
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cccea746738d9b1c1b63b0359b1c9d3336c738359b3603cccd91d9b1b303b4d89d66c6cc18
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrrlrlllrrlrrl part_lllllrrrlrrrlrlllrrlrrr

theorem part_lllllrrrlrrrlrlllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrrlrlllrrlrl part_lllllrrrlrrrlrlllrrlrr

theorem part_lllllrrrlrrrlrlllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrrlrlllrrll part_lllllrrrlrrrlrlllrrlr

theorem part_lllllrrrlrrrlrlllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd8d9c39cd83663b1d8730d5acd4679b0c35a9b361d3636c6707a3ac1ab4d9b0d66b1b61b363360d9ad1d38d960356d363986cc76c6d0d987533a986ccd5a6c6b435ad3360d96b4d8d61ad699b00dc719e29cd8d8cda6c61bb0ec39b1e0e5e235a6b4d86b34d66873ad0d6b4733b1c06e36c39e075a35a3674e839c6e01cd8e9b0e6c34dc6d873c1a3669ad866cd8d68c366b1ad1b536c359ad3606da36b439b81d363675839c7381acd6358d69ad1cce986b4d8d69b036b46d686d8db035b1b1ab535b0d66c1ce39c00d66ad1b2da1ad3665a3696b41b5397436b472e80
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6c6c335b32366c6b619ce36236cd8d19ad9b11ccd8d98ce71b183a5d1b32d991acd5a355b20
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cdad0d8e4e7361b1c8d9ab46cd68736c39ac1e39d68361d8d9ad0f4736c0e6e1b0357478cd7187336b0e74c1b5a3a6a86d347638d6e1b7039c74e0d66b1b3335a356e06cce6703a66d4e86d3a369d06d374074cd68e9d1b4366cd683670e71b63b0733a61ce356c6b0d66b1b8cec39701ae98e9c74e0e6e9803a6b4731a6a736b0db1b439e0d86cdc2dac4e9b5873868d6c66cd69b0d6a1cec3a7439ba01b3634e5a4d4db1b1b31b5a35a3a686cc35a6b35685b636c363646cd5a69ab535a0e9d0e9d1ce1ce39c00
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b370d366c738d839b1b0d9b1b31ce636c6ce06d360d9ab46cd86ce6374365a7333606cd8d9b0db1b86b365a03cd8e9d0e9986b358d9b06cd8d8e71b1d38e61acd359a06ad9b1b1b30d9b1b0d9b1b1b34d9a359ac03b389b34d876c6c6c35a6c1ad2d69a6b4d1b0d96b358d9b01ab59b0ecd86c3572ce1d9b0e700
  decide +kernel

theorem part_lllllrrrlrrrlrlllrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrlrlllrrrrrl part_lllllrrrlrrrlrlllrrrrrr

theorem part_lllllrrrlrrrlrlllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrlrlllrrrrl part_lllllrrrlrrrlrlllrrrrr

theorem part_lllllrrrlrrrlrlllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrrlrlllrrrl part_lllllrrrlrrrlrlllrrrr

theorem part_lllllrrrlrrrlrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrlrlllrrl part_lllllrrrlrrrlrlllrrr

theorem part_lllllrrrlrrrlrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrrlrlllrl part_lllllrrrlrrrlrlllrr

theorem part_lllllrrrlrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lllllrrrlrrrlrllll part_lllllrrrlrrrlrlllr

theorem part_lllllrrrlrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b6b364766c346ae59c3b363607664ecd8d0794eb230ecd19ab631ba4738dc1ad362d9b1366c5b323669b19b362762e40ecc747663a1b361b5b1b0ccecc6636cd8d8674766330dac6749b58e3a60357c3ad360e9b703acd1d9a0ead1d391c1ad8b5b1368e9749b0d996a6b46ccb664d681d33a6366c3b19729d98cce51d2d3a6680d6b1d31d3a1d3a31d6c68eb8d9839635b361d9836cd8f30d9740ea6764c7663a1d38e981ccd3a68e9a63b3475866cd1d8e8ec741d4ce9363a674c0369c67533a6363a761d3a0dc6c6cd073a334e9d26c6c6cd8356b4d68d9b01e6731d3a1b30d6cd8d68d980
  decide +kernel

theorem part_lllllrrrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrrlrlll part_lllllrrrlrrrlrllr

theorem part_lllllrrrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x757670e369b1d9836a36b1e1b33661ce399b6381b366c35c6b36b0371ad60ec99b63ad01b8cb66c6b4d86d9b0d9e36366c06d336c73980f1b1b3636c3666d3606cda371c6b9a35b40ec761d9b0eb60036bc4d99b38d7036d1735ac39d03da62f366c3741d007cf05a9e3730f0e71b875b01ce2e9e470e9c56db38c6dc8397331cc74e368ec740f31cba68074ab99acd61e66ae06b5a3acd835acd683a66ea075b38763a3a741e6b46c0f4e8756a399801d6db61b06ad6ce9c07993d8e3641d4c3ce8d96ce9c1ae3cc0f5ac6c3b6303b4d1dc86ea035ba8a353d666cd4e71b83726e607726d1ad03d5a3c9e6c43ad93603b2d197a718d07a664f34cd0c0eb4997678c75a2eb46874ba90d470
  decide +kernel

theorem part_lllllrrrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrrlrll part_lllllrrrlrrrlrlr

theorem part_lllllrrrlrrrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrrrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1aba5c7a13a7465d4ec8cec9d0ee360d9c0f4c9ec761ba1a0e94ea675a47b21b1aad6a355ca26d4cd58e5a35a46e334d98e719a6e30d8d5b51b2b6ca11aada99d51359699ab661d4cd6c86cd86ad4d5ca6ae5084d69c6e39d06d86d6c27331b3636636731ad1ad3968d9b0371a1b3639c3635b1c4d94d6c6d1b361b968dad0d66c1b341b2b5b235365b26a1ab96d26b91c8d3aa75474e873a262359ab1b1ab589b3635a3656cb1ab506acd58d8d66b1366c6b4732d3a65a356b01ad935b21d3a36371b613a7471a6e43c9b646c6d8db09d3a39d0d9365ad208
  decide +kernel

theorem part_lllllrrrlrrrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b9c4d6c6c68d996d8e6c366d06da371b0e740d9ce1b1ab589b39c35a3566ccd86ad603a65b363a74363569b4da11f31b472e90e9366c6cc6b4da358366c5cb358e99c72c3a7403a5ab1ad91dcc83a746e1a6a6ccd939c6e1a1ab65a3cc6b30d9c36a4da6635cc735b416ad3566ad0d66b0dd441355b39c3634d1b32d731b361cdd061ad69ad0ec3ad13536b35a1b66c1b56b0eb41a1ab66698db19c986d4f471988d6c9b1ca675368e9748c6cb64d8d6c5372356a6b46b4d68cd691d072d5365ca87334d635b351b1adc2793a33608
  decide +kernel

theorem part_lllllrrrlrrrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrrlrrllrl part_lllllrrrlrrrlrrllrr

theorem part_lllllrrrlrrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrrlrrlll part_lllllrrrlrrrlrrllr

theorem part_lllllrrrlrrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab54db23666ccb1b5b18356c9b2d9b1b0369d0d996b36272d334764d6661ad38d69935a6c6b4d884f29b361d93661b58d6ac1ad98d6d0dc1b2b66733986cc395cb361d9b0e703b3275a6c720d96c9b2d1b2d935a1ab535a35a6b40ec9d9b1b06ad986ea35a07663a3b31d0d8d69b1b362d5a876986ccd696b4386cd8d8d9b16ad90eb630d99b362d687981b2d4d6b60d96a6b5b003b27669a1979c4d5365b23cd8d8db109da6c3ad83a9d0d3b36346b4d8766c6cc36686ccd5ab1b0d6cd681acd39999ac36cd8d83666ccb51d69b01ad3a35aac76435a6b598037465d338d89e990
  decide +kernel

theorem part_lllllrrrlrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrlrrll part_lllllrrrlrrrlrrlr

theorem part_lllllrrrlrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ae5b34d36c47c65b39884f968b22
  decide +kernel

theorem part_lllllrrrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrrlrrl part_lllllrrrlrrrlrrr

theorem part_lllllrrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrlrl part_lllllrrrlrrrlrr

theorem part_lllllrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrrll part_lllllrrrlrrrlr

theorem part_lllllrrrlrrrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e719cc8eccd90ce95d988eb46cd8e876331b6a3b074b56b1b3583a7330eb47606ad98d5b30d9b0d9b66835a6d1a760d668d99b31b33661ad3686cd9b1b3606b535a8d9c36b3581cb340f3a8e70c765a3ab426ccd4d8e666a730e66699d8cd1b363358d3b1c680
  decide +kernel

theorem part_lllllrrrlrrrrllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d968eccd90cd8ec9a6cd8e71b0d66c6ccd360d6cd8e66c07666c8d9a6cd86b359b06d69ad01db33643b5a06e2b9a6763b0c6cd363a66c399c6cc6b40ec9a6b4d8e698d99b346b34d9a03b2d1d99b203669b346cd359b06cd69ad06e361b3635b0dad0e1ad3666cc366c35a6b468733636635a6c6cd1ad34d6839c6c366c6cd875870db33661b361b666cc341acd668d9ad0d9a6cd86d366c0d9b0da6c6b58db070d99b346ccd986cd86b635b0c35a69ad361ab4d5a1acd8d66c359ac6b34d606cd86cd8d8d9a6cd1ad3668386cd369b0d669ae360d9b0d9ac6cd68606d66b0e3b1c3acda1d1d8e0dcd61ccc734763639a1ad69b34366c63b1a3ad1ce31cd00
  decide +kernel

theorem part_lllllrrrlrrrrllllrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b358d9b1b3360d9ad35a0d9b36366c1b5a0d671b3363566b06b669ad06cd9b1acd0dad0359ac6cd8d99b306b4d66c366cd0de0735a6cd0da7186cd9b1b360d6b1ad61d836b351b38c1ad358e71b1b386b636c369d80d669ac6b35359a1acd8d68d69ac6cd0366cd8ec67306b4d9b0d5b3036733639c6c1acd8d66c359ac6cd35a06d66b0d5ac6b600
  decide +kernel

theorem part_lllllrrrlrrrrllllrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce39d0d3673863717323b1b361cd8736360e6cc74e866ce70c762db186b358d9a8d9b4366d1b6039d1ce19b8dc31b2d46b4d6a36c6e0d9b46ce0d6d1b361b63074e398ce747386355b388d6cd1b38d86d66b0dc6e06d3663b1ce00dad3586d69ad06d5ac36ad680d9b16c9ad1b370b64d9686cd8b935a371b1726b41b36366371b1b30db1b1cc73346da363c70f1c6c0763b0f1d80e71b1cc78f0e61b38d98d9a3671b386cd81acd8d69b0d66c6b4d81b34d8e69b0e66c6b1ccd8d60d66b46b3580
  decide +kernel

theorem part_lllllrrrlrrrrllllrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b38ce718d68e731b1ccd839c73869b3631ab476366c398e69b03569ad1cccd39c6686e38cd9c635a35ac6d1b386ce346d3634dc6036cd86d66b06d68dab6035a6c738b4d61b363569ac1acd63669b30d66b1b334d681d8ec39e0399b1b1ce36398733635a366731ad06ccd9a3666cd06b4d8d9a6c35b1b1b36360d6b1ad40
  decide +kernel

theorem part_lllllrrrlrrrrllllrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrllllrrlrll part_lllllrrrlrrrrllllrrlrlr
