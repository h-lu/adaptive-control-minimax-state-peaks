module

public import PeakReview.Proofs.MixZ28.Part0001

/-! Mixed root zero, proposed leaf ranks 25708691 through 25730998. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrrrrllrlrllrrlrllll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x770ee0ec760ec78763c0ed1d8763b078e3c780d7386e706b636c1e6c3b360ec7606d68dad836c6d83b4761d8ed00e71d8e1b6399acd603e1b878dc1e38f1e06b363366c6cd86e38d9b01d8db0f1b60e6c78dc0e9d873a1cf0e7603a7473a1d3b0e9d06e370e71ce035ac6cd8d6c6c039e1b8763b0e70763b0ec760f1e1d8f01ad8d6c359ac3b1d8763b036c6d87636c1d8ec3b1d806ce636b6078f0e70f1e1ce0d9b19b36366c6c0e6c7361cd8e6c1ce39c39c7381ce39c39c73839c73a1ce39c074d9b300
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrlllrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x73398d8d9b1b0da6d86cd8763b0ec76037331ae63619b66635b31cce7031d6362eb1cda11b36666b0cd6cd8cd9c618d6699acd98c1ab355a68d59ab30d6c6d361ad369b00e9c399cd1b1b38d86cd8d9b0d9b1b360d6c6b61ad8db0366cc1b64b66cc6ccd9c13696cd98d9c6cd82396d9b09d2db3610d6cb49ad9691ad6935ad20d666cb1accd9c661aad4d65ad286cd6366ac366b1b35603c0
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrlllrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3366399cc36c761b3c0db1b986d8db075c3ad83b1d80d9b19b3631b36366c39c6e066cd8cd6c6366c6cd86cd8e6c0c6cb8d9b18d99b361b360cd999b3631b3366c366c6cd8186b66c6730d8d6cd8cd986c35b36336619ad9b19b8c3606ad36359a9b0d59a72cd360da6c6d3661b4d8da6c035b1e83667347339a1b8e70d9ce07339c399ce0e71b87339c0d6c6b61ae635cc0d9b1b4d81b2d3366c6cd86b63618d9699ad368d9c30d5c96cd8d9b0d9b1ad826ad2d9a6cd86b63610dc6cb4e1b8d69c1b365a63672d30359c6ac6b36366706b33658d666cccc1b635b0db1ad8366b1b63580dad80
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrlllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrlrrrrllrlrllrrlrlllrl part_lrlrrrrllrlrllrrlrlllrr

theorem part_lrlrrrrllrlrllrrlrlll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrlrrrrllrlrllrrlrllll part_lrlrrrrllrlrllrrlrlllr

theorem part_lrlrrrrllrlrllrrlrllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7638e9c35a9d6c8e9b3660b6b4d9b304ee175a23a6b5366c6d819acd6cc31d99b30bb3310395ca76b35b05db09da2f11ad2d93a5c80ead4e5a6c78b93581da71b1ce4da3603b3346ad4d699ac6d33986e3c36701d59b38d9c3c71e380765a9d2e4d8d66c0f34cd8e71b00
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l (by decide +kernel) part_lrlrrrrllrlrllrrlrlll part_lrlrrrrllrlrllrrlrllr

theorem part_lrlrrrrllrlrllrrlrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f31d1d386ccd6363b1e1b63b01d3a363666ce39c371c6ce00f33939c69cce7039c726b366738d803b33b9c3b83b1e6035799ce1cce601eb1ec71d8ec07cc731d8e600
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_lrlrrrrllrlrllrrlrll part_lrlrrrrllrlrllrrlrlr

theorem part_lrlrrrrllrlrllrrlrrlll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x766c3b0ecd8766c0ecd8766c1d9b0ecd80da6d46cd86b53706cd9b0d9b3607368db0ed1da03b361db0766c3b360766c3b360ecd8766c06d636b0d9b0d66b1b360d9b361b366c0d9ad86cd6c1d9ad0eb600dd1b6a1e8db603b1c770ec1d6c3b43ad875b01b4d8da6c39b361b60f1c78f01d8ec3b361d83b361d9b0766c3b360356b1b1ad4d86cd9b0d9b0735b0db43ad875a01ce39c0
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrrllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1accd668d8d9b46366c6cd835b1ad86cd86d9b0dad80d9b19a6cd8cd6c46c74b366c672361acd3659b362363569ab3646c1ccd39b47380d5a6ad1b1b4da361b36366c1b4da366c35a9b436cd86d9b01b36366c366c6366c6cd86cd8d6836366c6c6b631b36366c366c6c1b0d969b3631b2d366c6b06c6cb4d9b18d969b36360d835a9b46d4e1ab58d6c36a6b40366e0dc666cd8e1ce363b1d81ad98cda635a6b91b1ad8c356cc1ce8ce366c70da6c6cd86d6c36c0dc72735b0d6c619cd3c7231acd9b18d5a6cd8c3639c9cd69861b4e39369b46ce01b360
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrlrrrrllrlrllrrlrrlll part_lrlrrrrllrlrllrrlrrllr

theorem part_lrlrrrrllrlrllrrlrrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x766c6cd8366c6cd86cdac8d9b590e6c7368366b46cd6873639b40e0ecd8d9b073339c68e6d4736a1da3b41b36366c36c6d81b603b33661ad39c6c738dc18759b23738d8e71b0c0f33639c6c1b36366c366c6cd86d8db06b635b0d9b06cd981d9b1ccd0e71b1ce391b36366e0dc6e0d9b1b360d99b3601d9b0d5b26cd8e70d9b1ce0e83b34d939c738738e706d00
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_lrlrrrrllrlrllrrlrrll part_lrlrrrrllrlrllrrlrrlr

theorem part_lrlrrrrllrlrllrrlrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f638ec706cd8e71b0e71ce1d8ec1ce39c0e6b981ecce668366c6c9ce39c361cd9b38075a3ce38d9c1e0f6879c6c68ed01ec761d3835a6b4d9b1b3603d6986d69b3639c6e00eb91b6b6607ac36d9b3800
  decide +kernel

theorem part_lrlrrrrllrlrllrrlrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_lrlrrrrllrlrllrrlrrl part_lrlrrrrllrlrllrrlrrr

theorem part_lrlrrrrllrlrllrrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lrlrrrrllrlrllrrlrl part_lrlrrrrllrlrllrrlrr

theorem part_lrlrrrrllrlrllrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lrlrrrrllrlrllrrll part_lrlrrrrllrlrllrrlr

theorem part_lrlrrrrllrlrllrrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1da7391ac6e4e7688d839c7279a8ed0e706cb56a74748d69c6b4c8b6726cd635b2741ad366b1ad218d6c74726cd8d66b0d72c7066e539d1b220ecd35c9399c9ae48761e571da0ec1abad987a1a35b26b69c1ce496b663671ad8d684db31c478d99c8bb926d286ccd98da6c6b4d8369c6b9361ae9833666cd1cce6d0d6c39b1cd874ec09b4da36369b91b360da9c72ae996a36a08dcb646b66385ce5b8c4d99b31ae6100
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrlllll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d8e5c9b0d9c96d35b18c6ae691ad4cdb3318d673303997389ab6475b0e62eb61cdb04e65ce21ad53a355b2d31ad580e397346c72e72361b35968d9b2d90d9b46cda8366b1b361b36366b03878bc4f1788d69ad0eb985cd7309d9ac2e6cd611cbd1397a20d6c56a6d8cb946ab996a1b398cb5366b86c5b3628d6c56a6cd8cb65030
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrllllrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d8db60b9db08eb6173c4366b6706736c91d99b0b9d620d66ccb51b365a1acd996a366cb50738dc371b0d9ac6e3606b60e6b61736c26db0b6d846db0b6d84dc5b886cd9a35a6b60b66cd1ad366c135b1b3616b6366d08d69acd9b05ad8d66cd826d366b42db1b35a106cd8cb94db196ca366c65ca6d8cb650d9b199b8b1ccccd9c661b38d8ccd96366c699b3633018
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrllllrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d69ad982dad35b04eb45d688d9ad9866cd6cc31e58bb2c4366c669ce3670c66b633935a6cd86c31b2cd35cc4cd666c9acd9b0c61adc663636d8cc6c35cccc66d9b19a340da6cd9b06d8e85b6366cd0db1b36609b6c362dad86da11b3366c366c6cd83666cd8733983359b361b36366c1acd9b0d9b1b360635a6ccd9b06b63685ad3666cd835b1ccd9c0872b366c5a6355b4b30d969a6e36339361ab366c5a60398
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrllllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrlrrrrllrlrllrrrrllllrl part_lrlrrrrllrlrllrrrrllllrr

theorem part_lrlrrrrllrlrllrrrrllll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrlrrrrllrlrllrrrrlllll part_lrlrrrrllrlrllrrrrllllr

theorem part_lrlrrrrllrlrllrrrrlllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b2d935a3c7a178f09cb90e656e349aad946cd9a3636c4cd6c6d86d8c63699c96d36c36c620d69d1e8cbc64e57321d572a7540cd966b1ce2e68e5b41e4ce9d0f2674c365b26cb472d4e5c86b64e5a35a9cb9026cd3969ad1ad35a0d72ae568e55aa08d9b1ad361ab53a8d5e349ab506d5a9ad0e85b335b1b0e96c6b46d93968db26b90e674e8135ab5361d5a9d410
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrlll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lrlrrrrllrlrllrrrrllll part_lrlrrrrllrlrllrrrrlllr

theorem part_lrlrrrrllrlrllrrrrllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e4eb59ac0fac0fa1c399d386e717391cb687a3b42e76c23973901ad4ecb358e785ce472dc80769b335a6c0f34db1b00
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_lrlrrrrllrlrllrrrrlll part_lrlrrrrllrlrllrrrrllr

theorem part_lrlrrrrllrlrllrrrrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ab999d386cd6cd26b590d9b93720d9b4da1b369b40da1d8ec3b1d835b53686da6c1b366c35b3606d80ecd8ecd8786d8ec18e9c74e1d98e3b1d8380f638f31c36738e781b366c1b8e70d9ce07339c0f31d8798e86ce71b836cd8366c760d9a733601d9b1d8ec3b1d835b07638e93b1d876386b600
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lrlrrrrllrlrllrrrrll part_lrlrrrrllrlrllrrrrlr

theorem part_lrlrrrrllrlrllrrrrrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad2e4e678c5b88d5b4b90f29366c5b278f0f47a0b9c46e52e4e95b3633466ba5306ad6c96d23a8335ac71d29acd968d5b4b90dca463c7275a39c19ba27535a63b31ad35a0ce75a186ae538da98d6b46c6b5381ae533a4e95b3633466ae94c356b41d68e6b60eb474d9b033b1d84ecc6b4d9b076635a6cd819d6c3b360c366c5a6cd8cd691b1d2b66c67231ab4d66cd88d8d5a6b3646c0e99a6d35b0da9866adc689b3635b0d6c6366c6cd86b4d68d83369c726d8d6c356c6186d4ce4da9c6d4c06e1cb3963969b4ce4356d2e470d969ce2d1ad4cda4d66b471ad306b4ba4d5b8e45ad23572d0360
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x765b343ccd6c708eb661d6cd3610f475a473d20ecd8d9b06ad98d9ce86b61cdc8e6da4399ce047666cd0d69ce8e74366c39b691cdb486e37021d6a372e7188eb4766738c40
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lrlrrrrllrlrllrrrrrll part_lrlrrrrllrlrllrrrrrlr

theorem part_lrlrrrrllrlrllrrrrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cabb3364746cd8d9b0d6a6d1b4d68d6c0c79c5ce2743666cd86b4e5b235b435a9ad46d368187369cb69139d35a66b63821d9636730d9b1b361b36366c39c7386cd81c3d9b306cd8d9b0e71ce1b361ce39c39c7380f40ed1ae4d99b8e0c78ecd8e71b0700
  decide +kernel

theorem part_lrlrrrrllrlrllrrrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrlrllrrrrrl part_lrlrrrrllrlrllrrrrrr

theorem part_lrlrrrrllrlrllrrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrlrrrrllrlrllrrrrl part_lrlrrrrllrlrllrrrrr

theorem part_lrlrrrrllrlrllrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lrlrrrrllrlrllrrrl part_lrlrrrrllrlrllrrrr

theorem part_lrlrrrrllrlrllrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lrlrrrrllrlrllrrl part_lrlrrrrllrlrllrrr

theorem part_lrlrrrrllrlrllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lrlrrrrllrlrllrl part_lrlrrrrllrlrllrr

theorem part_lrlrrrrllrlrlrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cda8d8dcc62da6e1acd359ad06ce9c1c8d9b53a1c725b398d5ab1b4e835cc390d5cb46ae5a1cd86d4ea366c37306c9acd359ac3669acd60da6e1cd367037186b535d2396a6d2e90d73a0e66ce1c39356cb46b4d686b365a366d06ce635ac6d3a06d8c0dca6e638b9472d2dcc64e55ad8c83729d1ab5d3a1c728d73341ba9c0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlllll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd74c70
  decide +kernel

theorem part_lrlrrrrllrlrlrlrllllrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b32d4d95b323655b8cb94366c6c5a9b38b5b1a1ad8e2d4d9b1b16ccd0399e3a0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrllllrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6e2e4d96e235a72d0d5ca6ad946cb64d5cc8366e1b3561b60d68d66b46b5872b3a59a8d66ad06b4da35c6b41b63670365b89b2e711cb939721ad53aa357349ada41cea8d5a9ab50d871b2d3716c8d69cb43695cb1b34b6961ccb539b16c8399ce1b361ce366e0359b30366c72d397235b41ad636a39c6b5607361b36359ac6c366c6d360e6d06b5a36396e26b646d35c83566ad46b35a1ccd6750368d9b1cb4d968d5ad06b6368d9b1ad81cdc03754e871a69b8d570d671aad60dcc3698d9a1b4cb3ab1e546ab56355acb06d1b26a1ad4ea35a9ad90da364d8d59cad46b3561e38d66ab81b368d873360ea751ad935a86c72672b536574b0d969ccb50e746ab58ea8399ce1c36680
  decide +kernel

theorem part_lrlrrrrllrlrlrlrllllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_lrlrrrrllrlrlrlrllllrl part_lrlrrrrllrlrlrlrllllrr

theorem part_lrlrrrrllrlrlrlrllll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lrlrrrrllrlrlrlrlllll part_lrlrrrrllrlrlrlrllllr

theorem part_lrlrrrrllrlrlrlrlllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ace39371b85ce26ae711ae9930d66c6c6ce2e64d6a35a98335b1acc6cd9636745b3631ad41ad3698d66cb474e2d9b135a07235b1d91d326cd63999b338356b4b4706c6ad699a369d1ad3230ea9c6ab6593ca87a54c730
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lrlrrrrllrlrlrlrllll part_lrlrrrrllrlrlrlrlllr

theorem part_lrlrrrrllrlrlrlrllrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1acd63635672b46b358366c6cd839b0da6c6b63686cd8e6c1cdb03969cb46d686ad4d5ca365a6cb506b6368d6e06cd1b358d8d9ab1b358366c6cd83a6b6036674cc6ccd61b86ccd98e66c3706cd8d69cb46c366c6cd839b0d9c6d8d86cd8d9b06e039c6d8669b1cb9c3670d9c39359a1b3a9d50e3934e71ce1b35986b9c1b8c6cd06ab5353356cb1cb51ba0d5e2366c36669ab358e71b06cb5986b635a0395a9ad70e86cad4e56ce341aad98d71c39c716cd1acb6c681d38d66d039731b1d33a74360
  decide +kernel

theorem part_lrlrrrrllrlrlrlrllrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b33658e673873874e8d9b06b1b8d8d8d983565cb1ba37439c3a66ce0d8d9ce871b036b3479c4cd9a731ac1b66637389c6d8da36c366035b2d26b9646ccd566cb1aa0e67386b83aa7951aad9698d56d33486c6d30
  decide +kernel

theorem part_lrlrrrrllrlrlrlrllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrlrrrrllrlrlrlrllrl part_lrlrrrrllrlrlrlrllrr

theorem part_lrlrrrrllrlrlrlrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lrlrrrrllrlrlrlrlll part_lrlrrrrllrlrlrlrllr

theorem part_lrlrrrrllrlrlrlrlrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7953aa355b329ad950d8d934d959b61b32cd586cb358d9b1672e0738dc6b81b370e1ccd0d754ea871c99b2ad9963956d8e2c359c59ad8b1b32b99b160d9d3aa0d731c35a0d56d8cc6ab5c691cd2e64da5cd8874cea9d506b9c386c72cd36966b0d59ccb435671cab586cb3635966b035b1ae61ad83666cc1ab59a4d5aa357349ab6690dd530db18e36c699d2c6b6364b6c661ce2d4e9b17321aae5635b2b0d995b2c72ad9c581b8e371b83686cd80e95b2b1d52d56cb351d50e8e4e5472ad9ce1c726a3695b98cd340e71aad5a8d72b06c35c8
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlrlrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x72ad6ce1c64f2a35a74669b4e369b0d6ce0d8d99872ae67387469a836b4e0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlrlrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6da36c636cd86cd8e8339a78e9863669b3631b366366c6cd06c6d3635b1acc360d5ad1b1b5386ad68d68d6a6c0d5d3271d4c6d334d9b19c8d8d5b4cd1b06ae66836cd86cd8d9b06d9b0d9b1b360675a3a70eb4735b031cd98d9b1b360db31b36366c0d8d6c6ccd6c1ad3666cd81a1b36334d9b19ad23636969b363391b0d669b2cd91b361ab4d59b236072d397238e4d969b2d91ad86ad68c3636996cd638e46366c6c6b631ad36366c35a6b1b06c6cd8e3a6366c6cd86b3630d836a71c9b5368da9c0366c37169cd8ce61ccd36a71b4e06ad6a6748e1ceb42d936b46d6c19b8c3573346c6d31ad3568d8d6d1b0356d3267526d8cd366c7474c363574cd186ada99c81b0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlrlrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b92e939a768da619ae688d5b53390d69a93c673705ad89d6c369d0eb61d359cb40ce69cdc11ab94cea4e966cd8ce46c6ae998c1d4b4e56ad68cd19e523a836369ac71d32da713a3a472cdc5a356d4ce435cc9ad1a18
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlrlrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrlrlrlrlrlrrl part_lrlrrrrllrlrlrlrlrlrrr

theorem part_lrlrrrrllrlrlrlrlrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrlrrrrllrlrlrlrlrlrl part_lrlrrrrllrlrlrlrlrlrr

theorem part_lrlrrrrllrlrlrlrlrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrlrrrrllrlrlrlrlrll part_lrlrrrrllrlrlrlrlrlr

theorem part_lrlrrrrllrlrlrlrlrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1aae355ac3659b1b2b5835ce0db18d68e71e386ce61ba37439c7381b8c6cd8d9c0d56ab1d951aab658d56b8b06d86cc6c6ce35678359c6b3837471ce8dc0d9b46c3666cc0d59cad46b35686e3c3566ab581b8da361b346cd8d6c399ce1b360d9b1b0db1b36072b94d9a5d28d96a732d90ea9d51aad535aa0e71b386c35a359ab1b358738d9e0d99ace06d368e6c1ae36700e55b632d46ab6996a1b4cb4e71ccdc1b1a733436569ce371e0d8e4d40da6c73b24d56e506d83726c6d30
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cccb5d53aa1c69a8d6b531726e6334d436999a9ad4daa36c6d836c36366686cabaa751b636a1b1a6cb40e99ad68da1ad9874e1ca6b3668d68dc69b8d86ce6835b30e66ce1ae60d6d53a1e4721ce8b54d6c9d1e63872835c9b383731d531b0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrlrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrlrlrlrlrrl part_lrlrrrrllrlrlrlrlrrr

theorem part_lrlrrrrllrlrlrlrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrlrrrrllrlrlrlrlrl part_lrlrrrrllrlrlrlrlrr

theorem part_lrlrrrrllrlrlrlrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrlrrrrllrlrlrlrll part_lrlrrrrllrlrlrlrlr

theorem part_lrlrrrrllrlrlrlrrlll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d399b360ce9b3670635b31b3366c1c6d8d99b360c3b45ba275cc2db443671ab5a361ad636359ab1ad606e1b3366c366c6b4d83706cd8e5a72e46d0d672d1b51ab4e56a35a6cb40db0d9b1ab5a361b3636366c6cd81b81b64d99b360e3731b3366c1c35b31b36356b46c1c6b663671b360e0366c6cd86cd86da1cce70cdc1b36366c39c6e0e6d0d9b1b361ac6da0733670d68e3699c3666cd86cd86e1b3670d8e06cd8d9b0d366c8e71ce16d8d9b0369b1b361c9b346cd8d9b0d35b1b380d9b1b361a7361b398ce6d06cd8d9b0d9c39b0d9b1b361a736c00d66b46d8d8db1b60e9d1b4e80
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d9b2c3a6cb365b20ece7161d365a6d33640d8f47687a3b581b0d6c6e362d9356c86ce716367319b4c6b4da3366b8606b639c5b26b436738b1ce3670cd9b18e9d16d8da207275cb0e9b2cd6c66c83b3561d36666cdc33640e60d6c6c6e361b1b3636361b36366c3a366c6b606cd8da39c6cd834d9b1c68d6c6c6b563686c6cd8dc3581b3366c38d9b1b386c3666cd866cd8e0d9b1b6361c6cd8d6c361b38d9b0e366c7386c06d8ccd4d9b1b4731ad0d956cdc3634e50d9b1b469b2c6cd8d9b0d8d96c1b36363394d9b1b361b1b8cd01ce35c35cc0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrlrrrrllrlrlrlrrlll part_lrlrrrrllrlrlrlrrllr

theorem part_lrlrrrrllrlrlrlrrlrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x735b30b9d13a6b6619cd7308f1727a2dc4399b361b36366c1c6b670e66ce0e1b3366c366c6d360dc399b361b36366c1c1d35b3833a6d18dc9ccd9b071b4d6ce0c0d6c66e1cb46ce366c34dc35b19b81d338d635cc671cb81b362e9b0d9c78366c6cd866d3586cd8ba6b60366c5b87338738d9c336c35a5b80366738d86d636c36c6d8369b46d3680
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrlrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7a636b6630f64c6e5b361839d1cf20db6339d1ce0d61dc4cd9b1b4d86d81b66c71ccd86c37389c6b636359ab46b60d6c07a6372d9b0e0f4c6d96cd8700d99e8e360d9b1b361c6ccd86ccd9c335b06cd8d9b0e39c6c6c366c6cd871b33681ad98cd6635cc5b0e66cd86733631b3670cd9c06cd8e34cd9b1b86c7435b1c66a6cd8db0d63a0d9b1ad871ac738e70e36c1b3636c34d99a366c6cd871ad806cd8d8e67380
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrlrrrrllrlrlrlrrlrl part_lrlrrrrllrlrlrlrrlrr

theorem part_lrlrrrrllrlrlrlrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrlrrrrllrlrlrlrrll part_lrlrrrrllrlrlrlrrlr

theorem part_lrlrrrrllrlrlrlrrrlll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4d8e9d1b4e86e90
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrrllrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d368da6d0e4d6c6cc366c6cd866b663666c0d9cc6cd86ce366c1b31b3391b36366c3935ac6b8e0366c6cd86ce1b4d6c1b38d9b0d3a6b606b6368d6c6d839b1b0dc6ce0d9b1b361b31b4d9ac036c716a6e32da71a1b4cb39b1c5b286d3636c2e64d9b1b16cd8d90dc6b61b16a6cd8db0b671c80
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrrllrrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4e5a363716c9cd8b711cb4e5c83566ac6b3586e355c3566ac0e6c36a6c6b365a359ac1ad8d68d731ad81cdb0397272e46ad687362e744da5cdb08dc5c9b2dc41cad4e65ca3569b2d435ac7546ab5355b281b46b3968d8dc5a73a2d91ad3968366b1b361ce3670d9ac0e9ad80
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrrllrrlr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cda2dc4e6d85cda2365c9b8b90d6696b634c6cad6c6c987358b9c4d9a5d35c20d671aad86acd966873371c0d68d5a6cb46b35a1b4b358d73199cb0d5a732d41cce635b0e66e1cb981b6366c0e6b1736c26cd8ba6b611b8b7139b16e21aad9b1c9356ccd236696d35c26b4b66cc41cab58d6ca8d95ac6aad960d73071ce2d939b617323969b8b435b31a66d331b368d98cd6cc661d362e5369ad8674c839c6b386cd661ba370e71b80d66cc0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrrllrrl : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lrlrrrrllrlrlrlrrrllrrll part_lrlrrrrllrlrlrlrrrllrrlr

theorem part_lrlrrrrllrlrlrlrrrllrrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8e5a72e46d4359ad1b3586ace56a359ab40db4366c6b358d86b6368d6c6b606e8356a6c6cb93717235a72d06cb4dc5a8d69cb43695a9b4d2e946cb4e65a81b61b3635a72d1b50d9ac6cd86cd58d9ac0db40d99b361b36359ac6d071ad9c366c6b6360e1b3366c36a6c6b4d968d66b40f0d99b361b36366b1b41c0
  decide +kernel

theorem part_lrlrrrrllrlrlrlrrrllrr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrlrrrrllrlrlrlrrrllrrl part_lrlrrrrllrlrlrlrrrllrrr

theorem part_lrlrrrrllrlrlrlrrrllr : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lrlrrrrllrlrlrlrrrllrl part_lrlrrrrllrlrlrlrrrllrr

theorem part_lrlrrrrllrlrlrlrrrll : start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrlrrrrllrlrlrlrrrlll part_lrlrrrrllrlrlrlrrrllr
