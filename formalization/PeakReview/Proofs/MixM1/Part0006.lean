module

public import PeakReview.Proofs.MixM1.Part0005

/-! Mixed root 1, leaves 118071 through 137425 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrlrlrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e34de707383666ce1cce63666cc1b34db1a6cd8d06d49ccd399b1ccd0d9b1b386dc3636c6e0d9b51b87363700eb2766680ecdc1d3b0d9a6d35a06d98e9acd41b358d9a6b4d09dc6c3b1d86d35a366d0371b8d8d9b0758eb435b1b361ad366c0366e1b3639c1ad366c35a6cd835b1b1b63606cd8d9b0d9b1b361b36366c01b34d9b0d99b38366c69ad8db06ccd9c0e6c69b36346cd8d9366c683659b324d9b1b361cce46b4db0da6c3671c8739c36c36c6d8366b361b61b35b0db0366b46cd86cd8d9b06cd68d8dac6c0733933666ce13671c9b36363900
  decide +kernel

theorem part_lllllrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllllrlrlrrrl part_lllllrlrlrrrr

theorem part_lllllrlrlrr : start.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlrlrrl part_lllllrlrlrrr

theorem part_lllllrlrlr : start.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrl part_lllllrlrlrr

theorem part_lllllrlrl : start.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrlrll part_lllllrlrlr

theorem part_lllllrlrr : start.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d35724ea8e4d5b361ad26b668d99cc46cd60
  decide +kernel

theorem part_lllllrlr : start.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllrlrl part_lllllrlrr

theorem part_lllllrl : start.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l (by decide +kernel) part_lllllrll part_lllllrlr

theorem part_lllllrrlll : start.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad93635935a9b46b4d82dd16ae89a6a74cb535a35a684d996b6323655aa4da6d1b4da1b36366c16b4d97235a6b4359ab1acd609b638da70e66ce0b9726cd86b4d686b363566ac11b3635366c6c2d69a6b4d84dc71a5ccd8e20
  decide +kernel

theorem part_lllllrrllrlll : start.l.l.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b70e3cb1c35a6cd86cda986b3591d98d6a738c399a750e9c0
  decide +kernel

theorem part_lllllrrllrllrlll : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6e3c3c6366c6cd835b1ad86765a8ea0d66cd8d9b072e4cea43761bd21d9b14eb8dc36688ecd8a799b1a906cd8dc706cd8c6cd8d92da66c7533b36349c1b36366c11b8d8ea7551c366738356365b25b363ab275468d9a6cd820
  decide +kernel

theorem part_lllllrrllrllrllr : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d4ecd836e83761e0d9b1b8d86cd8d9c0d6b94d730db506ba74b1b074e3a9d430d96ca6ccd99c872d4ec660dc71d8f079723ad81ad3a2d9b1ac9b38d966c81ae36b5079b0ec3aad13a8d6cce6394d4278f0e70e8d6cd5a3ac0d5c6bac7603b366c3ac65cc9b41d9b1b53681c6b99e4c733986b63974e06cd21d699a33b3636371881b334e66c1ab2d93669b34d9ce075836ad4da0db33668d84d69b474c6e363e18e3999b1cc6b4399b1b1e631ac6ad66c33640e99a61ce3635d5135356cce5c910
  decide +kernel

theorem part_lllllrrllrllrll : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrllrllrlll part_lllllrrllrllrllr

theorem part_lllllrrllrllrlr : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x77ccc19de71b8720ee67386cdc01b66c6b436e370d9738d01eb46356a6b4d80d66ce1b366731b86b4e61e3c363999a036972a3f94f9079c0dab64d726d03e38e61b56366c6cd80f61bb4e07663a733406cd98d6c6cd8e9ce0d9b1cd83d19af18e6391e33b16807639ad30d8ecc73646b839b3871cd9c36d0733a6356366c4d8d5a9ca6d00
  decide +kernel

theorem part_lllllrrllrllrl : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lllllrrllrllrll part_lllllrrllrllrlr

theorem part_lllllrrllrllrr : start.l.l.l.l.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f47a18f2c32d693cc746d38dd98ec19b50d9cb41ad6c9d981b34d9b0e9d1b6668db341b5a1b7a1c789a89b63763b03738f470e71ce0d1ba66906ccd36683572e486d6b4760de63a0d9b173a3b3629d950e6730d1ae674c6b6180
  decide +kernel

theorem part_lllllrrllrllr : start.l.l.l.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrllrllrl part_lllllrrllrllrr

theorem part_lllllrrllrll : start.l.l.l.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrllrlll part_lllllrrllrllr

theorem part_lllllrrllrlr : start.l.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb4f663cc3b1a3969d8c1aec761b2738d036cb69d80
  decide +kernel

theorem part_lllllrrllrl : start.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l (by decide +kernel) part_lllllrrllrll part_lllllrrllrlr

theorem part_lllllrrllrr : start.l.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x75a2ee276479c6e1b383ad36074e82f935b1c6ecc336836356ea2b511b652ec75a1b1b398d8d986d8b69d8e1a36b3471d21ab51ba8dd42b536b5385484
  decide +kernel

theorem part_lllllrrllr : start.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_lllllrrllrl part_lllllrrllrr

theorem part_lllllrrll : start.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllrrlll part_lllllrrllr

theorem part_lllllrrlr : start.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab668ec5c9d339c18d6c8dccd24d9b1b361cce70d73831b34d9a3c9d186b366c39c731cce61c3572cc0
  decide +kernel

theorem part_lllllrrl : start.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrll part_lllllrrlr

theorem part_lllllrrrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cace746e16ce237471729ae56359b362c3a6b560b9c6c43672b1acdc717282d9ab1b366586d35b04d69b361b5a16da3c26cd8b6711acd8d66c359b1acd82d9b1b3613746e16cd88732d4e56a35b1acd86da1738d89b362d9c416ce2cd4d9b166a359b2b308e9ad1ce85b389b3669635ac35ac6b42e66c46b4e8da62d9b135a6b46b4c5b3621b32d4da6b46c5b362355a6cab5416cd58d9ac366c6cd826b36359b0d66c6ad0b66c6ce13a747385b362356c6b46b4c5ce362738e62d9b10d5a6b46b4c5b362738d8b66c46cab6693550b66c59a9b34b351aaccd610
  decide +kernel

theorem part_lllllrrrlllrl : start.l.l.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3cc5d88d674b4366d8db05d89ad8db0d6762c6ce960b66c7384769d0bb1369b1b358d685cce620b66b1b35a1b366c58d9b362c1366b636c16b69b426d3635a2d9b11da6c2ecc4d9b16cd886cd8d9b0d66c6b360b5a6d1b361399d3a16cd88d9b1ad86b36359b05b36366c26ce9d0b66c416b62db135a3b17626b4366c5b29ad1b362d9935a08
  decide +kernel

theorem part_lllllrrrlllrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cb4d9ad8db05b69b4235a769b42f310dc6c5cc9b36366c36c6b9582e9b46e11d38e9d82d9b1366c6cd86b35b163a59d8b05b4d8d9b082d9d8b1b3b161b36716366cd8b04d6c6d86cd8d9b05b4d8d69ad09b34d9b0d68b66c46d38d9b1b360b99ad35a1366c6b61ad16cd886cd8d66c366c6b4d82d69ad1ad35a1359b16cd88d9b1b361ad3635a6c16b4d68d69b4274e8e750b66c416cd8bb135a366c5d89ad0d9b16a6a6cd8b94d608
  decide +kernel

theorem part_lllllrrrlllr : start.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrlllrl part_lllllrrrlllrr

theorem part_lllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllllrrrllll part_lllllrrrlllr

theorem part_lllllrrrllrllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8f66c0ec7ad036678f1e0766c3b5a0366cd8d9b0d9b346cd9b01b66c366c6b46d6b01b3635a6d368366b686cd8e06b66c6cd86b6635b303ad1d3a1ad3635ad359a035ad369b41ad9ad0d9b1d6806cd8e71cc39a6c74d8d9a0d9b346cd966c1ad9a35b2cd80d9b1b361b6c1acd8d6b1ad40d66cd86cd399ac1d3a3a741b36366c374383db071f0e1ece60f0f61e078e71ce83c70dc770c3b3586ad66b46b4d99b01e369b0f3a06d36c6cd8d9ce07806b5a6c5a6c35ad362d69b84d835b362d361ad9b16cd8981ad366c3669b360db1ad399c8366c6b4d668d69acd01f0e36371b0e71ccd1d38e9b361c6b03a7474e8366ce1b3986d359ad075a6b400
  decide +kernel

theorem part_lllllrrrllrlllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x79ccd8db1ce06d67381b59b36366c0db67301b363b1b8e376c7606f3806e71368db3626d0e9c6d9c4e0366739c6e38399cc6cd80d9b1b1abce8736738738ec7406db8e7407ad0d9b1e38fa1c3b1e1de88f4036b4d9d3a00db3626c6d9b1361b66c4d8db3626c06d363bb360e3766c1c1b36366c00
  decide +kernel

theorem part_lllllrrrllrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrllrllll part_lllllrrrllrlllr

theorem part_lllllrrrllrllrllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cf13678ed40ecc76703ae91d99ad03669b5368d91b63684e669ce34dc639475a6686cd365ccd86cb669b03a86cd2da66acd0d9a5d3a36681e6731b1cb2336ab63521d96b1a8cd73308e73d0739e0798e61f991ba746c0fa8eb40ecd8da1d5b40736c366c6d936839b1b363a75037386c6d8e0d9b272b9c69ce387321b4da6e436cb71a6c3999cce01b3668e71b34366d31ce9b401d5b346ad9a0ced3623738b43b36366c3966c6ae506799b11b5b1ae616b635b083ab59a356b06766c46e7168797319a4ecd88eb4d4b66c403669b273391cce49aad369b1b0dccd30dac46ccd9366c78e30d9b1b26cd36369c6c0dacd1b9c5ce26c1b59a36cb993600
  decide +kernel

theorem part_lllllrrrllrllrlllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7c38f1c3b61d876b60e839b31cc6e70d873c3669b6360db1d0369b47a741ae1b38d61b3639b2369b43ad359a35683996ce60db1b46d636b075a6b41ce2d81b38e8d63671ac3666cc6cce9c1d98f306b2d9b00d9b1ad3586cd636686b4d68d66c6ccd0d69ad1acd60399cc76c38f8686cd39a3c6e38731cd8e606b3639c374e866b474e0d66c7387a743368e9c06cd366c3669ad358366c6cd686cd8d9ad00
  decide +kernel

theorem part_lllllrrrllrllrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrllrllrllll part_lllllrrrllrllrlllr

theorem part_lllllrrrllrllrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8ecd8dc1e1d66c3475a74e839f40f61bc0736c3d3a0d98e71d1ac366c6cda7075a6cd86b4d66c074e8b9d381b363743acd8d6839c5b00db35a1ad358d9b1cb435a6b46b36399a0366c734d8e69b0f19b1cd86d363358e701b66b0d9a6cd61b358d9ad00d9c67b0e575a0f61b0ec6d1d8c39c71e718f4c1d9b1ad1ab4c1b38d8b669b361b53606ab6669e2d2ec71c435a6b16e8d69ad01ad96ca3769683559b3354d99b2b9006d730dc6e0e59db0c73d11b4e9c3758c1b2cd8dcc66d30d9cd98f1b30d806cce69b1d8cd86ead4355b23d874375686d5ab507a380eb4733986cf168d9d330d9b3346cf46c99ac00
  decide +kernel

theorem part_lllllrrrllrllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrrllrllrlll part_lllllrrrllrllrllr

theorem part_lllllrrrllrllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x766c37660ecd86ecda035b4db078cf46e80
  decide +kernel

theorem part_lllllrrrllrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lllllrrrllrllrll part_lllllrrrllrllrlr

theorem part_lllllrrrllrllrrlllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1bb61dcc1d8f60376c3c3d1e0371e63730ec7541ce9d1ba075a74c39c746f3837703cc1b8e3a39c799cc1da03b66c1d93b360ec9d66c01d8b6c71c8f3899d3a3a60dd319bad0f60f98f380f476a0f3276c11f1e1c3d8ec0ecf18766ac1e7166d343aab5c6c400e9d1d3a16cd89d68ed0f8ad87b15e2c0b99ce11d3a3a70b66939c7a574a3b416ce70874e8d8b664f38ad1d9a5732875a3b41738e708e559d68e392e66c40
  decide +kernel

theorem part_lllllrrrllrllrrllllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6bb19e66c3bb00dd88daf31e60dd60e478cf1e1b61bcc3c1b8e213a761f43c1b86d72626d3346b636c35e70b46b5836686e6789ae70734e6c0f4e83b34e668da13ad1c723d8ec3b1e07b1d8763b01e6e19b89b30f2e4bce139973881b3606d8e392f4e8e9d071e96b489a875638d33b32e71358799a5b21d589a88
  decide +kernel

theorem part_lllllrrrllrllrrllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_lllllrrrllrllrrlllll part_lllllrrrllrllrrllllr

theorem part_lllllrrrllrllrrlllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d9ca8e8d64d9d1acd60
  decide +kernel

theorem part_lllllrrrllrllrrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l (by decide +kernel) part_lllllrrrllrllrrllll part_lllllrrrllrllrrlllr

theorem part_lllllrrrllrllrrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b98d8fa1f06ec760f66c073cc370db39c35cc1ec366cd86cd9b01e98f61b358d6c01ae63a2dc6e1b38356ce239c7387339c1758eb43ac7668366c1ad3a2e7473a10dce26d46d8cbb1d9a1cecc1a36e8dd080
  decide +kernel

theorem part_lllllrrrllrllrrllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b8e39d661b835a6b30dcec1f606ec760dd8ecd01e636ce0f31bb1c0dcdc34db86e06ce70d9cc69b3b1c36c01ccdc6e0d9b383678c74359ccda1b399b0763acd0dd980d9ce1ae61d26cd9c367383746e80df81bc1ccfa1f7401adc6c3733c81f4a3c35d5383a706f0d8dcc3a6cd39b839e039b38d86d9b31c0f38b35879566ac1d59b0ec06f0e37e81b0e71b9c70f20d9b1b4369d1ba6e1c3b06d3a3ce9c31d981d3a3a7403674719b3636371874cb6c761c873a8d39c6c3536c76987274ecd30e76078e336600
  decide +kernel

theorem part_lllllrrrllrllrrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lllllrrrllrllrrllrl part_lllllrrrllrllrrllrr

theorem part_lllllrrrllrllrrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_lllllrrrllrllrrlll part_lllllrrrllrllrrllr

theorem part_lllllrrrllrllrrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ed87875a6d83d80eb479c6cd81bb6074ecd8d9b037671cc0766c6cd86d38dc9b903ad875a3b343ad1d66c03ce3670e674e07a3a74758ecc03b36366c35ece7026fa11cbe71c137ad081d9b1bb0f80ecd87661e9b169e2c3ad3a62e9c4ec5e201d9c6ce1b4e36983b39874e8ecc766003af186ec3d83d687a0db3635b0d9d3a06db36075a6b43ac6cd836d9b003d6c3d683a1bb38e60f6683d1e83b3635b0d9d38781dcc7a0f4e8c761e9674b0ec0799cc733983ce361cce9d01e669b343978c6cd3668075a3d19b1d9b0ea6cd836374d9a1b00
  decide +kernel

theorem part_lllllrrrllrllrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lllllrrrllrllrrll part_lllllrrrllrllrrlr

theorem part_lllllrrrllrllrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lllllrrrllrllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lllllrrrllrllrrl part_lllllrrrllrllrrr

theorem part_lllllrrrllrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrrllrllrl part_lllllrrrllrllrr

theorem part_lllllrrrllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrrllrlll part_lllllrrrllrllr

theorem part_lllllrrrllrlrl : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1de9c1f21b9c73874f30375a6d01adc8e3671d6c399b386b981f46d8e8035bd837439ec1cf601cd9b46d43b1b388e6d361b6350d9b34d9a3669b3581b6c35b1ad1c1d8d69ad839b46cd883a71b38738cd4738e4d961b36366cd0d5b3586d68369b619b4d8d0d9b1ad986d361b363300
  decide +kernel

theorem part_lllllrrrllrlrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ddb03bb6039ec1cf6c036cd366c366cd81d8d6c9ad907366cd1b36683b1ad35a06e6731e9b0e8f3870738e68dac6d1b3603b361b2d69a3669ad3580d9b3639c734369b1b34e681d6c365b31b2d9a01b636c366cd86cd8366c6b51ad936836c6d86cd8db06d35a369b0399b361b339c6c1ccda39c6c6c6cd8366c6cd8d9b01b35a3666cd83669ad3586cd359ac06cd9a366cd8366c6cd36686cd8d69b40d6c9b2d986cb668d5b3400
  decide +kernel

theorem part_lllllrrrllrlrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f46cd9b0e9d981b66ce1ba0799e383c6d86db075b0d9ce703c6b701ec747383d2e436ce6366b0d6d1b6c06d9b1ad86cdc00f46cd8dd86c3b4c6d9c6cd879c006cd8f46cd9b0d6c0d9c78db1d03746c7366e360dc6c74e3a63b1c6ce0d5cb981b3635ad1b406cd8db39c1b3635b1b43666d3800
  decide +kernel

theorem part_lllllrrrllrlrr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllrrrllrlrrl part_lllllrrrllrlrrr

theorem part_lllllrrrllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrllrlrl part_lllllrrrllrlrr

theorem part_lllllrrrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrllrll part_lllllrrrllrlr

theorem part_lllllrrrllrr : start.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f3b07b6079c3c8f630371b1b66c366c3b6877036b4d9b06cd9b06b66b43673600fb43e0f461b8de0f1e83b36c39b06d9b186b66c35b1ce0eb5a1d9b003a67467cc761da3d0738e9c0dd8e39c39c7380f333ac71ce075733980766397668d9b360ecd1b3983a766874ec00
  decide +kernel

theorem part_lllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lllllrrrllrl part_lllllrrrllrr

theorem part_lllllrrrll : start.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlll part_lllllrrrllr

theorem part_lllllrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b9c69b8e1373348e4dca9b6694736a0b5793b09ba46ecc49b64da8de6326baa417b276613d4eb423a7a43b3639275a644f4a7b14753d28766c7314ed36323aa9d5409b4d8d92e71b1b24738cba9d51b1c926cd8e9b0d9b0bb1d1d3a1b361366c6cc6cd85d38e70d9b08dc6725d38e70d9b09acd2e666904da71c96b34b6669363648d95b594d8d24bb38b1e9687589d58f4ad43b2c75568175a68eb635a09d8e392eb3344758e392ecc49d9a6b0cbb4d893b3619766c48ecd865e712754baa4175938ecc9c3993ab1d9c658753aa09d52ea936364baaa6691d52e936364ba66924
  decide +kernel

theorem part_lllllrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x72d394d668d6c69b26cc3592d5a6b46d8da39369c68d66b06cd8e5c96b21366c6b46c96ccd668d99ac235a6d1b26d39a366d06ad46b4e66361cd8dac3692d5b311b632d925acd8d970d648d9b196cd324b59b1b4e2e7135a1b363569ad05b3635a6b0d69b3609acd66366ac2d6c6d11b36a35b42dc6e135968db31b59b06d93ac1764ecd0ea766826cd3a70bcc436c6c5b389ab474e8e4e9d1ce82dac42e5c9ad1d6a6d42ecc4e5a1ad35a3b53a85c9cb4135b19b63a1b6339c16d4db23a75086cd9b0e2dad1c4db1c5cc8d65b26ccb91b26b4e65c8d9ad05cce634dd1b084
  decide +kernel

theorem part_lllllrrrlrllrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x74ec370b71c4d66b1ba38b94db1c5b3886b635672b416b63672b43a6d8235cac6cdd1972874e174ec37426b63678b43a7582e761b13a71d8ec1b3b1d816cec760d9ce08d9d8bc46b37319d886bc968dd6485ad63672d0e9ae9609f1723ac3d9b0bab66c11dc5e20ead1d61d9b1b13cc82eb4761ed85a3ad0758ec3b638b9475a043665a9b3a6370b71c4738cd98b9c753a1c9b8e750e7042d9966f0d8b6711d36c370b6713ad1d687a3ad05ce39886b996a3959cf4370b671043959cdb0d8b71c46cb92dac9b51a736a8d842
  decide +kernel

theorem part_lllllrrrlrllrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cdc65b8c8dce32392d6ac6cdc65a874e136996d389b334e7186cd8d4b66c69a86ad25ce2e53996a366c6cd86b616b366c37609ad98db0d36cc6d10d66b1b3398b6673108dce337189b9c64725ad98db2364db26f1e11b4dc833666c73a3706c9ce3b346d8399ce06cb435b98c6b586e925e71b23b43aa743a9d1239996ce634923656cd8c92
  decide +kernel

theorem part_lllllrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrlrllrrl part_lllllrrrlrllrrr

theorem part_lllllrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrllrl part_lllllrrrlrllrr

theorem part_lllllrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrlll part_lllllrrrlrllr

theorem part_lllllrrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74e8e9d83636692d7631b46b3a5a35a66c13a761b1b1b8e525b3635b0e95a9cb926b4235b25b2d923b275b1b06ad46cb64d6cd8361aec91b8d8db12d5ab5125b334d6c6c335a5b0d6970d5c5c492d99b36366c16cd9b1ad826b6368d5a6d0b66c6b446b66c6c2d6d8d84d99b3616b3588769b0bcc4d6d85d88e9749d98bb10e71b66c3b05b3b3475a09b34d9b2d82f65b3411b39367382dd93b3042e96762d1ace961ec2d3d6a17c23969ec2e41356c6d86e93686dc5e23b0ed4eb4276416d4da372cd1ec5e268235b26c6b4b926d36365e926b416b363d2744d9ec65ca3ac084
  decide +kernel
