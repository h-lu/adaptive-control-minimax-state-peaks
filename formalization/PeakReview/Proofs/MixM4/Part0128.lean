module

public import PeakReview.Proofs.MixM4.Part0127

/-! Mixed root 4, leaves 2511850 through 2531002 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrlrlll : start.l.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x736c8db0ecc4d5ac9d8ccd8dc6c69d8b06d4d5cad06d8dc0e6d46d869ca6ad54d5a6cad436a6b5a0e4db1b860d699b31d3a34d986b4d9a359b1a6ccd8e606d5b236ccb6906cd8d8d9ad61ad60dc71b8e06cd635a34ec7468d6c6cd87361a6cd6c36738398366c6b1b1ccd635c8d98738cdb1b0d935b1b361ae35c1b303a745b1b8d8ce9d186b36335a74639c6c66cd8d68c0d99763393661b38d9c36635a68dc6b61b39c1b38738e70e701b64d699b31b363a34d9806b4d68dad0db1b0e4d9b51ce1a3569b32b651ab535c6c5ae3621ad356a35a6ad41c9ab568d69b32d436a6b4d5a0e980
  decide +kernel

theorem part_lrrrrlrlrllrll : start.l.r.r.r.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab4d69b1732356a738d8b71b10d69ab51ad365a8398d5ab1ad3996a1b535a6b41d38396c9ae45ad35a26d8b5ac4d96d22e5b49cb6446d36c396c2d9b1ad84d69ab51ad356a1b62d9ad05ad68d66ad4365ad6086ccad94e71b865b363235c9b45ad3626cb69396c8b96c9ae441c9ce2d35c9ad173236c6b85ce26cdac396d0b6c6b843569ccad46d32d4d726b45b4da20db1c0
  decide +kernel

theorem part_lrrrrlrlrllrlrll : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8db46e0db1b83972723b51b8e986e36b6606cd9ac39b06b8dc70dc703a6b98d8da9ae606b5a35a732d0d9b681ad8e6e51b839b51b81b8cce71b4e1b8c356a74cd46ce2d9c4d69ad1b3621b36356a74ce50366c6b718e67836a6ad6c681ad8e569ccb94366b5a00e6731cc6cc6cdb4366e0db1b0e5c9c86cd8e6d1b839b1b839c73873836b661b3a61ada35b606ce6d0d9b06cd8e6d46e0e6c6e00
  decide +kernel

theorem part_lrrrrlrlrllrlrlr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccd6c730dc6d3686cd83b46ce61b8dad81b366c39b036c9b1b93a1cb4dc8db26c1ccf0d35b1d33740d9ad35a1b36036c9b46d386b4db2369b06ce6b60d8da6e46cd83673686cd81ccd369c730e5b3626cd91b37136c1b2d4d6b62396cd89b364036c6cd86e35c1b361b36d0d9b8366c1ccdc34da6c6cdc0d9b1b0dad86cd86e8d6d81b363606cb9b1a366c6c36c6ce1ae3706cd8d836a6c7386d368e70733d0d369b1b3c0d9b873600
  decide +kernel

theorem part_lrrrrlrlrllrlrl : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrlrlrllrlrll part_lrrrrlrlrllrlrlr

theorem part_lrrrrlrlrllrlrr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b6366c36c6c39c738738369ce1b8db06cd8db06cd8db46e0db1b80e5a6cd8db06d68e6c6e06b9c6366e1cd835a6e336706ce6d0d9b00e66c731b31b35c35a3670e71ce1ce06cd9c369b38399cb1b361ad8e66c36c6c035c6bb1986b99874f0d671a738daa3673839d80d9c69cd8dc39c06d368da36d1acd9b1d1a1acd9c680
  decide +kernel

theorem part_lrrrrlrlrllrlr : start.l.r.r.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrlrlrllrlrl part_lrrrrlrlrllrlrr

theorem part_lrrrrlrlrllrl : start.l.r.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrlrllrll part_lrrrrlrlrllrlr

theorem part_lrrrrlrlrllrr : start.l.r.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ccb5a4e6731cc6cc6cdc366c371b0e5c9c836c9b32ec6731b303666cd8d879c70366e1d86ce1b1d35b0db436c6c366c761b381b68d730dc6da0d9b1b8366e1d86e38399c69ad8e6781b366c366c1da35d30dc6da0d9b1b601ad2dc71b26c366e1b361b31d8b91b4d6c39b43670d9b8761b3806d935a696cdc3b0dc70d9839b5a40d5aa6b4e65a86d4d5ab41cc6d8f0c6cad4d9b196ca35a6b45ce272d939722d69ad10d56ccad46cad4d9b1973283936a9ab9968736a8720
  decide +kernel

theorem part_lrrrrlrlrllr : start.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrlrllrl part_lrrrrlrlrllrr

theorem part_lrrrrlrlrll : start.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrlrlll part_lrrrrlrlrllr

theorem part_lrrrrlrlrlr : start.l.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7576361b3a1aeb1a366e340d7740f6363d1c3935ad47638f61c1da6d0ec6b9606cd8ec74e01d9731b8bb5c3686c1ab639c66e63600
  decide +kernel

theorem part_lrrrrlrlrl : start.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrlrll part_lrrrrlrlrlr

theorem part_lrrrrlrlrrlll : start.l.r.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad94d5acc8da6d0da9b470d9c722d6696ccc6b4d4cd69ad186ad63599acd6341b2d4d974c8da6ad641b6368d9c1a35a5ae3626b92d9b1b3611b61ad935ad2361ad4d56cc8d8d6a469cb4d68cd9b1b1a6366c6c6d8d869b8e3670e66cc34396c66b634d1ad98d36c6c6ad86c83565b3632738cb5a6b446ad994e665ad363035ad1b6686d8db0390
  decide +kernel

theorem part_lrrrrlrlrrllr : start.l.r.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab2e664d65ad3a2365b34c9b2d69a90d6a6ad46b54d6c836c6d1b360b574ad1d32d935a6b45d3306ad4d6c9b2d06d8dac369b41a35a6b16b4d689b36366c366c2d99b31b3611ad86b4d8b5a6b44db1b1b3616cd8d9b0db1b60c35b06ad93665ad3236c356c9ce32d991b605ad3a2d693a6b61cd85b398ec235a6b45b8d8d8c6cd8d9b0d9b833666ce1b39860e95b26ce2e946b4cb99937196b4d68835ad1ad686d8db030
  decide +kernel

theorem part_lrrrrlrlrrll : start.l.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrlrrlll part_lrrrrlrlrrllr

theorem part_lrrrrlrlrrlrll : start.l.r.r.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce366c2d9b1b1b2d863666ce16ce36366c6c30d66b1b336709ccd6366c6cb40e5cc56ccd9c34c6cd8d968b666e361a61ad2d9c72c4d9a5b38d9c20e6c6c356cd8d1b6361b4e6398da6d1b360e6c6c1ce36369b1b0d6c9ad91ad4da1b4db0cdb1b181b3398d9c6b8738d701b38d8e6c6c335a6b46b4da1b362da6d068e66c738d866b64d6a369b0d69ad46d3683606e336c6c36635c6cd86ccd61b30d7331b6361b370d8d9b46cd836c6c0d9a6b4d8da6c0d731a6d8d8dc6c3646cd8d9b0d9b16ce1b362dc41b34d9a6cd806cd8dc0
  decide +kernel

theorem part_lrrrrlrlrrlrlr : start.l.r.r.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad97318e6731b8d8d9720e6cd8365ccd626b2d9c7310e5b3531b973186d86e4d6b34360dc6365b31b361ad3968dc6c1b64d9b1b0d9b1a6b8dc1b3636074d365b1b30d99b386d368dc3716c81cb358d366c6c6c3666b869b336396a3660e69ad986d365ac6cc06b4d69b1b30d69b34d9a0d6b46d681b36360
  decide +kernel

theorem part_lrrrrlrlrrlrl : start.l.r.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrrlrlrrlrll part_lrrrrlrlrrlrlr

theorem part_lrrrrlrlrrlrrll : start.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4da369b30d6c6c6ce360db1b0e71ab686cda6c1b3839b47869b4da399b81b36361cb4dc8da730d5ad1ad35a0db1b0399a6b4d68da6c0f199b398e61b363706b4da366d835c6c6d368366c6e06e64d9b1b60e6d1e1a6b64da399b81b3636c06d36398e5c9ae46b4d680e71b8e1b3661a6ce70ec346b535a35a6d0d6d1b35a0d98e9c6b6361ce3670721b399a1ce38d9b0d99b30e4da71ae38733661b30d9b1cc6d368d9b06ce1b38d8da6d0db1c6ce360d9c0d66cd8e6036c70
  decide +kernel

theorem part_lrrrrlrlrrlrrlr : start.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b2d9b1b0dc6c369b1b386ce38d9b06cd83a9cd8d86cccda7361b3836c6c0d9a738d6366c0d99b361a66cd8d8d9b1b360d98c6ce363716c3366c5b4da1b362d9b118366d1b361b636c1a6d8ce718d99b30d1b3636366c6cd836635a6b46cd86cd68da6d0721b366c1b3366c34d9b1b61b336c1b236cc6cc6cd8d366c7360d98366cd80d98
  decide +kernel

theorem part_lrrrrlrlrrlrrl : start.l.r.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrrlrlrrlrrll part_lrrrrlrlrrlrrlr

theorem part_lrrrrlrlrrlrrr : start.l.r.r.r.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b363568d39b1b86cc68d9b1b1b3636c1b31ae38d9b0d99b30d98365cc69b6363563661b64d98d9b1a6cd8d86cc0d69ad16ce326cd8e70ce5b26b461acd4cd9b198d99cc66ad8d68d0366cc6cd9a1b58db036636731d1cc6b4d1ce35b0d9b38366366e1d86cc1acd8e5a8d98d9b1b361b38366c731ae366c1b8d86b636c39c6b836c6c074b36636731d19ac35c9ad1a7336346ccd635a34d9cc6b4681acd968d66ccd835ad1ad681b8e0
  decide +kernel

theorem part_lrrrrlrlrrlrr : start.l.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrrlrlrrlrrl part_lrrrrlrlrrlrrr

theorem part_lrrrrlrlrrlr : start.l.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrrlrlrrlrl part_lrrrrlrlrrlrr

theorem part_lrrrrlrlrrl : start.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrlrrll part_lrrrrlrlrrlr

theorem part_lrrrrlrlrrr : start.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x76ce9d08ecb678e183b31af8660e3ce3d1d60d8ecd666b81ce0d74e61b1d730e60eb91d6c1b64d6b341e31d9b19b38d86d8cd58d9ac6b40f1e1bae407670e8ece6876703d1e874f303e2d3639c71b31e2e41d68e6c3b335a1d9b001e4e8f64d74cf4300
  decide +kernel

theorem part_lrrrrlrlrr : start.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrlrrl part_lrrrrlrlrrr

theorem part_lrrrrlrlr : start.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrlrlrl part_lrrrrlrlrr

theorem part_lrrrrlrl : start.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrll part_lrrrrlrlr

theorem part_lrrrrlrrllll : start.l.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ce3670af2a746ae751b85a368738f2a741738e708ea6ad9ce1d85a1cda874da39b416ce36709ba38b4d5ab46ad365a875356ad05ba8d88d6cc36ad1aad56a1d35ad066ce9c3b09b8b64e96e23a5b89ce4365a6ce2d91b32d935b16ce20cd5b2d1aad4d96a87535732d061ad9b183573a8dc2e51b46ce63b0b4d5ad1ace65a1d35ad05ba3708d6b02ea6add471686f2a1cda37410
  decide +kernel

theorem part_lrrrrlrrlllrlll : start.l.r.r.r.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x738ada6b61d3686728d7330e9ab6873a1c9d8b1b3370e718d6c6d366c0d9b0e9ab6873a1c86ad69b460d5ba8e2d1b46ce70ec32db1ad8753572d066e388d738c0e4
  decide +kernel

theorem part_lrrrrlrrlllrllr : start.l.r.r.r.r.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad39a35a6d8d0d56d46b539a0d9c33a9ab5a1cda8698db1a6cd86cd8d86d368d69b4db01b8d86c6b4da36c69b360d5b46b4da0d9c30db1a6cd86cd8dc1ad35a35a6d8d9b01b6361ce1ad368da6cda0d5ad1ad35a0dc70c6cd8e70dc635a6d8db06d8d9b0d9b036c6c366c369a6cd86cd8d86b4d68d69b4db01b6361b036ad1aae5a87536ad066ce63b09b4d8d9b0d69cb472d4dc839356b46b536875356ad061ad9b1872b54e68d729ad0d56cb646cad539cc0d98da71ab7238738da7072366c69b636c1b636c39b0739398e69b36366c06e361cd4e635a734365a9cb91ccd4e60d9c0d99ce8d68e700d98
  decide +kernel

theorem part_lrrrrlrrlllrll : start.l.r.r.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrrlrrlllrlll part_lrrrrlrrlllrllr

theorem part_lrrrrlrrlllrlr : start.l.r.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x763b0cba6ada1ba869d8ec30e9c6b63686ce9c1cc738e70e46b4d68d69b30d5b46b4d683670e71ae3686ce9c1cc0d5b8e2d1b363b0cd98ea9aad6a1cdaa1a6ce70ec3035ac6b9c61ad4d73303939bb1d8646ea1cda8dd418
  decide +kernel

theorem part_lrrrrlrrlllrl : start.l.r.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrrrlrrlllrll part_lrrrrlrrlllrlr

theorem part_lrrrrlrrlllrr : start.l.r.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7536ce28dd439b46e8339724dd47169ad8d9b0e9ab60cdd1c46d46d356c3a9b50cd9cc761366cd86cdb0e706d36366c1c9ad8d6c3a9ab6830d6cd8c1ab9d46e168da3751c5a6ad68d69b43a9ab5a0b751c46b66067536e38a3750e746e08
  decide +kernel

theorem part_lrrrrlrrlllr : start.l.r.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrrlrrlllrl part_lrrrrlrrlllrr

theorem part_lrrrrlrrlll : start.l.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lrrrrlrrllll part_lrrrrlrrlllr

theorem part_lrrrrlrrllr : start.l.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e69cf40f23b397b09e2f10767303b39789b0766c1d6cc3b6035cd9d82fc939766e0e0e7c9079d807d89d8bb3c1e06e70db641b3b07670e3b3c9b076c0eb61f06b63b03b2f1f2873c1b9079c786e8e1b1cbc70dc6e83e51cbad879039c733c00f272f11cf72400
  decide +kernel

theorem part_lrrrrlrrll : start.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrrlll part_lrrrrlrrllr

theorem part_lrrrrlrrlrlllll : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ab4e65a8d56a6cb550d9ac6cd5a0ccd6b1aad56a1d35b0536c66ce29cd3b186d3a63a7306cb5366c5b388d65ca9d335b107266ab536c672a35c572a734db14359ccb46ad36716a834c3656a9ce51ae539a1ab4d96a355a9cb541c99aad4d6572a3656ca9cad94366ad1ab4d56a0d31ce539c366c6a6b6366c0e99b29d3987394e703670ce56d8a74e51ae539a1cab54db19b3623656b29b4e981b3860da6b5873616b98e89ad365a8d5a6ccb990dac6cd5a0b5ad1b3568736b046b661b358d9ab4369b582d99b31b3984d96a6b62d991b2d9396d886b4d96a35a732d9066b3996c8d5a6b8b664366b46cd5a08d6ce302
  decide +kernel

theorem part_lrrrrlrrlrllllrl : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrlrrlrllllrrl : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd68d66b50db1ad60b366c6cd61b36c16365aa6d8cd9b11b2d539a6d306b3665b23569b32d990666ad36716cc8d56a6d8cd9c4366ad1b365a8330d69ad51ab536a1b358d9ad0666b35a8d5a6b50d6b1b358331b3939cc369b8356a6d2d646b54d9cc0d33656a9cd36986ce53a7306b4d996c8d5a9b2d641a60
  decide +kernel

theorem part_lrrrrlrrlrllllrrr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x72d539cc369ce0d69b2d91ad4d720e4cd56a72d6472b54e7306b356a3569b2d90698e71b398e66c1ad8d9b0da6b60733698e9cc39cc7381cb935a1b3a63a70e6c6cd8e66c0d716ca9d34db1873364e9cc0dc6c4369b6366c1b36c39b06d4e6369b06cc66e539c35a6b634356a72d91ab539a836631b36c370d9c366b98d9b06d8d6c39b40d96c9ad0d9b1b361b6367306d35b0e6d07398e70e69b36366c07363620
  decide +kernel

theorem part_lrrrrlrrlrllllrr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrrlrllllrrl part_lrrrrlrrlrllllrrr

theorem part_lrrrrlrrlrllllr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrlrrlrllllrl part_lrrrrlrrlrllllrr

theorem part_lrrrrlrrlrllll : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrrlrlllll part_lrrrrlrrlrllllr

theorem part_lrrrrlrrlrlllr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad8d9ac366c2e66cc6b6135a6b46b4d686b58d9ad05b35a359ab50db1b358235b30d9ad1ad3686d8d6c19b339b18d99b309b4d8da6c359ad1ad36833569ad46b5361b35a366b4186cd98371b16b4e26cdb0dc2e6c6e11b61b36362d69ad136c6cd61b3616d8d6c39b08d6c0b66c745a6d4d5ad0e6d0b71c46d87336636730b6731d84d66ad46b4d6c86b58d9ad05b5356ad439b4235b306adc7168da35b1c5a6cdb0e6c2d9b1d11b604
  decide +kernel

theorem part_lrrrrlrrlrlll : start.l.r.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrlrllll part_lrrrrlrrlrlllr

theorem part_lrrrrlrrlrllrll : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ba8d8b4d5ad1ad365a1b58d6b4174dac374236b0d6b1acd5a1d35ac15ba38a6cb5366c5cc8d9c5aa6d8cd9b10d66cb46ad3665cc83335ac6ad3996a1d4d6ac143957368dc2e51b46e362d36b1b356873685ce8dc236b02
  decide +kernel

theorem part_lrrrrlrrlrllrlr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd96a3569ccb6435ac6cd682cd6b1b3561d36c14d9b172a6cd8cd9b186cd8cd9b13a69ad8c1ab4d9b172a3956a6cd8b66c41ca6cb4d9b17323665a9b363366c4359b2d1ab3665b20b0d5a9acb991b2d5399b21acd5a359b2d4199acd96a3569acb990d9ad1b35682c74cdb18e9d3439cc74e0d9972a6b63366c61b62d993a69b6303671366c5b2a6d8d35b186d8cd6c4da74c1ab5366c5ca8e55aa6cd8cd9b106ca0d9b46e15b8d8a6b3568d66ccb50db1ad682cdac6cd68736851b58d9ac366d0b369b61ce14d5a6ce2d991b2d4d9b16ce21b3568d66cb5059b356a359b32d90dac6b5a0b02
  decide +kernel

theorem part_lrrrrlrrlrllrl : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrrlrllrll part_lrrrrlrrlrllrlr

theorem part_lrrrrlrrlrllrr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce2d369b61ce16e388da39b61b85ad8e89b35a359ad0d9b60b69ad6873611ad8356ce2d1b46ce2d39b1b16e388da0ba9c6adc7168da1ce36a6d04
  decide +kernel

theorem part_lrrrrlrrlrllr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrlrllrl part_lrrrrlrrlrllrr

theorem part_lrrrrlrrlrll : start.l.r.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrlrlll part_lrrrrlrrlrllr

theorem part_lrrrrlrrlrlrllll : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrrrlrrlrlrlllrl : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7394e70e69b3634355aa733711cadc539cc0d9c3355aa739472b94e686ab65a8d56a74cd50726366c6cd86d8db06d8db0e6c1ce639c39a6cd8d9b806cd6b0e6c2734e6366c69b6366c0e66a9ce61ce539c0dc70d0d9b1a6d8d9b06cd6c39b06b94e68d69ad8d9b01b6361b1ad39c8d726d8d9b0395b29d3946b94e68371b0d1b36c370dc6366c6cd86b6366c1b4d6c39b40db16cd689b2d90d9b1b361b635b06d8d6c39b06b94e68d5b26cd8d9b01cd8d86c0
  decide +kernel

theorem part_lrrrrlrrlrlrlllrr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b636c366c366c6c35a6cd8d1b3634db1b6036c6c3670d69b36c1b36c39b06b94e68d69b36341b8d86c36669b635b0d9b0d9b1b81b4b59ad1365b21b4db0d9b0d9b1b0da6cd8d9b06cd8d9b0db1b60371b0d8366d87361b8e1b3634d6c6cd836c6cd86cdb01b6361b1b6366c366c366c73835a9ad1b3634db1b36036c6c361b2d9b135b2365b626b4366c6cd86cd6c16d8b66c4d6d20d8d9b1b361b4db05b62d9b1365b621b3634d9b1b360b66c6cd86d8d9b046c0
  decide +kernel

theorem part_lrrrrlrrlrlrlllr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrlrlrlllrl part_lrrrrlrrlrlrlllrr

theorem part_lrrrrlrrlrlrlll : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrlrlrllll part_lrrrrlrrlrlrlllr

theorem part_lrrrrlrrlrlrllrl : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrrrlrrlrlrllrrl : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4d6c366d0db1b0e6731ad8d9b0da6d80d96c9ae439a6cd8d9b06d8d9b0d9b606ce539b0e6a7381b8d86c39b46c731b398d9b8369ad8366d86e06cb66b4396c86b636730da6d8366d86e0e731b3670e66c1b36366c36c6cd80d96c9ae40e6d1b86ce1ad36c6cd8366d86d81c99b6366c366d839b46e0d6a7346cd8d36c6cd80d98c73339b61b86cd836c6cd86b60da6b61b61b8e1b36364d6c6cdc0db1b361cda06cc60
  decide +kernel

theorem part_lrrrrlrrlrlrllrrr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d8d9b0d9b60b65ad89ae4366c6cd86d8d9b05b6366c366d82336c6b61b3686cd8dc1ad4d9b1b360d9b1b361b6366c06ce18e56d8a6ae51ab94d5a86d8b66c4d96d88b96d89ad911b62d9b1365b622d96b626b644d9b86cd86d8d9cc15ad8d9b0d9b60a0d6c9ad16ad4d6a1b2d6c4d6c8b5b26b446d2d9b1396d88e5b626b64366c6cd86d366c16d366c39b4231ab535a8d6a6d0d5b29ab51ab5356a0e56d29ab946ae5356a1b4b66c4d6d22e5b49ae440
  decide +kernel

theorem part_lrrrrlrrlrlrllrr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrrlrlrllrrl part_lrrrrlrrlrlrllrrr

theorem part_lrrrrlrrlrlrllr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrlrlrllrl part_lrrrrlrrlrlrllrr

theorem part_lrrrrlrrlrlrll : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrrlrlrlll part_lrrrrlrrlrlrllr
