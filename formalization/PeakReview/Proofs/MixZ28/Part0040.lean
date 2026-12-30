module

public import PeakReview.Proofs.MixZ28.Part0039

/-! Mixed root zero, proposed leaf ranks 26551712 through 26573779. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrlrlrrlrrll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cb9786396cea6d981ad9b81b336b60e5b6036719b63636872e4da5c876c6366c76cc36d981b3b1d81ae4db1b835a738035b8d8d875a3a7339837b039e86c35a675a346b634e5ce1b306b98dd3501b38cd738f47c81b360f4738e706e9b363981d366c35cc738e701d730dd6c0f61d5ce01d9b0d98dccd8d9a0e71ce1b361d99b3839c7380f1b279b21e63663d8738d800
  decide +kernel

theorem part_lrrrllllrlrlrrlrrlrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e8fa0e7a0d9c399b678c3733c7036b3a6c1d3667637007a3e83e475cc039c7386cd8759b360e71ce06b5a366c359ce1b360798d9b0f61ce39c0e9d8758d9b01ce39c364ece361ce360d69b1b31ce39c366c0e71cc69d9b0d986cd8d4e71ce1b3403671cc6d8e3661ae635cc3cc6bb1b03c7836d7306d5ae6076356cd66c0d731b34d9b63601d68eb43ae61b99d8e006d9a6cd839c73835ad8d8db1b60d9b1b3603671d8ec1ad361b33666cd83671ce03ad98738e706d9b8e1b3636701ab9c359b0dad98738e700ece39c1ce3986b6c6d1ce1ce36074e8e9c366c36cd8d9b0738e701e71b0e71b0dce398d9b039c7386cd8766c6cd839c73800
  decide +kernel

theorem part_lrrrllllrlrlrrlrrlrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8e39366e86c6e3837386c6cf1e0dce0369c6d368e6738738d87339c39c7301b339c74d98d69ce3601ada638dc6ccd3666a0da71b359ac0371cf06d86d8e1b5b0dd1b66c0d9ccda0dc6f41b606da63369396cd8c786da6306cec760dce0e5c9b8e706e70366c6e361b99b1ce360e733639c6c06e39c37366c1b9ccd807368cda6b618d9ab51ce356a0d96e26d8e6c00
  decide +kernel

theorem part_lrrrllllrlrlrrlrrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllllrlrlrrlrrlrl part_lrrrllllrlrlrrlrrlrr

theorem part_lrrrllllrlrlrrlrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllllrlrlrrlrrll part_lrrrllllrlrlrrlrrlr

theorem part_lrrrllllrlrlrrlrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab66c6c36b986dae6075cd0dbb01e8f439e81b33738d86e71b074e71ce0ec738e700e5d63ac3ae61b673800e671b638d9872e4da5c86cb9c7a3b41b835ae706ad9cc1b66cd0d669b36c6c06e8dd0f46d6b01b6cd0db660dae6366c6cc1ad731b3636700eb46d686d99ce0d6ccf1c003ca73d60e393a6b361ae639c7381cdad81ec36ae703701ae7c86e1cc3a6b367074b66d3607a3b9681e8eb9a0d87b30d9c7383665ad98d9b1b3603ac6b4d686ae72366c6cd80e9cce706ba6cd9b01d6b43a6b367000db38ce787a3e81b360793c7a1cf41b3872e71d730ece6035b8de007bd0cd0e9ba333ae61b5b3073d41bd0e00
  decide +kernel

theorem part_lrrrllllrlrlrrlrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrllllrlrlrrlrrl part_lrrrllllrlrlrrlrrr

theorem part_lrrrllllrlrlrrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllllrlrlrrlrl part_lrrrllllrlrlrrlrr

theorem part_lrrrllllrlrlrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrllllrlrlrrll part_lrrrllllrlrlrrlr

theorem part_lrrrllllrlrlrrrllll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c35a6cd86cdc0d9ab51b356a1b38d6b0366c6b61acd9b0d9ce06b5a366ad0e66d80e9d1b636c1b39c1cd8e6c3a6cd876366c0d69b61ad3673806acd63665c6ccb83566b1b32e3665c0d69b32d91ad686b35355a6cb40738db1b60d9ce0e6c6c76366c3a6cd81b6368d9cc6cd80d5a9b32ce6586ad4d9966ccb06cd5a8db0d5a6cb35600
  decide +kernel

theorem part_lrrrllllrlrlrrrlllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e38f360f46cc7a366c0e71d874d635a6cd80e6761d634ecd1b341ae8e99d8d40e6d1cda1b38371b4d6369ac35b1b361b36366c06e369b474d9b0e9b3601ccd66a6cd8d9a366c6cd80d9ad366c6a6cd8d9806ad35a369ad0d9b03b1b1ae636686d3a6c1d3a6cc39d81cce6336cd86c366c66cd8c35a676c347335b181ce369c366c1ba366c35b61b360ec6cd86ce70d9b03b1b361ae6366c1b66c3a6cd80db361b361b66c366c1ce39c3635b361b36075b0d98ecd86cd8367386c6b5b0d980d69ad1ad35a1cce700
  decide +kernel

theorem part_lrrrllllrlrlrrrlll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllllrlrlrrrllll part_lrrrllllrlrlrrrlllr

theorem part_lrrrllllrlrlrrrllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce70d9b0d9a6cd86b4d9b0366ad1acd5a86cb698366c6b61b366366cd06b58d6b439720d6c6d86ce63673074e36c6d81d366c39b3835b1b3586b6366b40e6c7361d8d9b0ec6cd806cb354d9b166cd8b0d966a9b362e366c5835a6ccb651b61ad366c5b3235b01b4e36731b360e66d8db039b1b46d8d9b0db1b381b6363a6cd874d9b00d5a9b362cd9946ab5366c59b3286b568e359b2b51d00
  decide +kernel

theorem part_lrrrllllrlrlrrrllrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738e70d9b0d9b361b360d9b1b1b339c366c0d9ce1b31adb0d9b0763635cc6cc0e71ce1b1ad9b0d9b06cd8ce71ce1b0738e70d8db361b34366c6738e70d80e66ce1b360d9a6cd86cd86cd8d9b0db30738e70d9b0d9b1b361b3606cd6c366c366c6cd86d98367386cd86ccd6c366c06cd9b0d9b0d99b361d839c7386cd86cd9b0d9b035b361b361ab66c3b0738e70d98d9b361b3601ad368d69ad0d9cc0
  decide +kernel

theorem part_lrrrllllrlrlrrrllrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d9b1b0db3635835b361b361ab66c36c0db361b69b06db0d9b0dad87603b34d1b66c68766c366c3b361d07663acd0ecd86cd1d9b0e0369b1b4da1b360da6d1b36366c366c6ce0d9ac6cd86cd68d9b01b36366c6cd1b3636686cd8d9b0d9ac6cd806ce366c69b36346cd8d9b0d69ad1b380d99b334d99a366c6cd86b36366c01ad35a8d69ad4371b80
  decide +kernel

theorem part_lrrrllllrlrlrrrllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrllllrlrlrrrllrrl part_lrrrllllrlrlrrrllrrr

theorem part_lrrrllllrlrlrrrllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrllllrlrlrrrllrl part_lrrrllllrlrlrrrllrr

theorem part_lrrrllllrlrlrrrll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrllllrlrlrrrlll part_lrrrllllrlrlrrrllr

theorem part_lrrrllllrlrlrrrlrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7a3ad837a0dc636d1adb0766c3a6e078dd0f475b00d99726cb66c46cb9365ad886ae4d6c8d5c9ad41b39c366c35a6cd1acd9a03786d6c1d6c3b3607b0f0de81e8e8dd366836c6cd87a366c0dc6db06d9b0e9b3601ad935a35a9ad0d69ad1b4d681b3639b1cd0d9b1b8d8366d3686cd686cd8e69cd00d5ec3ad837a0dc61ae2da366c5b43a6cd86d8dc0e6c72e1d9b0db3603665b3626cb6646cd8e6c7341b2d99356cc8da6d1b36366c01bd0e34db39874cd73075b0ece607b0eb60de80d9c5b3626b2d9b11ad8db0d9b1b3606b62da366c5b43a6e1ad8cdb01b362d9b13665b3623669cd8e683665b3626cb6646cd8e6c73400
  decide +kernel

theorem part_lrrrllllrlrlrrrlrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7b0ecd837a0de870ec6b6c1ad8cd9cc1b6730e9ace701b66c3a6ce60f61d6c0366c5b3626ccb66c46cd8e6b1cd81b362db0d9b16d835b1b86cd8cd6c06cd8b66c4d996cd88d9a74d8e683665b3626ccb66c46cd39b1cd00e9b398758d9b6075b0ece681d6c36cd839e81b363366ce0d9b19d366c0d6b1b36c1b363366cd80d6c66b986cd8cd9ce0736730ec7339c01b36337318d9b19b3630d9b19b58c6cd8cd9b18366c5b26cd8b66c46cd8b69366c5b3620d69b361ccd6c6d81ad3669cc35a734e600
  decide +kernel

theorem part_lrrrllllrlrlrrrlrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad8db0d9b19cd6c0db361d8d9cc0db361cb6c1ec3ad80db61d86adb1b3606ce6366c366d86cd81e8e8d73660ec6cd86b98d9b00d6c9ad1ad4d686b4d68d69ad0366c734e686cd8e66c1ccdb1b4366b4366d386b5a0366974d9b06cd8bb1b3606b98e66c399ce1b66c06b2d9b0d997366c0e9b361d8db601ad9b1b360d6cd8d9b03666b61b361b36366c36cc0db4d9b06b5b1b3606ba366c35b61b601b2d9b135a8d5b349ad435a9ad1ad935a06ce6366c366c6cd86ce7035a6ad46ad356a1b3568d9ab500
  decide +kernel

theorem part_lrrrllllrlrlrrrlrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrllllrlrlrrrlrrl part_lrrrllllrlrlrrrlrrr

theorem part_lrrrllllrlrlrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllllrlrlrrrlrl part_lrrrllllrlrlrrrlrr

theorem part_lrrrllllrlrlrrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllllrlrlrrrll part_lrrrllllrlrlrrrlr

theorem part_lrrrllllrlrlrrrrll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d371bc1b1b71e8eb40d9ce035b31b34e668d9d3a1b1ce37a1bd039ce00d7a2ceb98767381e8f6073d0d81e663d1f306c6cc6d738372d9b03ae61d359ce03e475cc1e8f9800
  decide +kernel

theorem part_lrrrllllrlrlrrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b8cd739c1b8369b46cd87363706b98d730d7386cd9c0d9d3b036e1b706b63666d835b1b3636c0738db3986d9cc00e6c6c6d3639c1ccd8d9c7306e8d9d8ec0db0d6d1b3686b335b0d69a6b60763b0dae7073673806db436da0d999d366c1b3353a6cd80f4786b6738356ce7000d73e4370e61d730e9b39c0f47b03d1ec1c366c673366c1b3634ec6ce60758d99b3835b346cd8d6cc074db60d6cd9c0eb5874d9ce006ccceb987b607ac3ae606f43703cc6cd35b06cd8d3a6cd981b5cd0ea6b366c075ce0e9b6c0f47ac06cd339c731a35b19b363435b1b38d9b06b639c6cd81d8d9b1b8d835b31b36366c035b29b5a476366cc3b1b36703a6ce61d8d9b36000
  decide +kernel

theorem part_lrrrllllrlrlrrrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrllllrlrlrrrrll part_lrrrllllrlrlrrrrlr

theorem part_lrrrllllrlrlrrrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x736667c8eb983d1f30371b03b27a3ae60de83670dae61b6b981d9ce0db3981e3b43d1d73003f4586b5e8f60dd0d980ec9af3d06c1ba0
  decide +kernel

theorem part_lrrrllllrlrlrrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllllrlrlrrrrl part_lrrrllllrlrlrrrrr

theorem part_lrrrllllrlrlrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrlrlrrrl part_lrrrllllrlrlrrrr

theorem part_lrrrllllrlrlrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllllrlrlrrl part_lrrrllllrlrlrrr

theorem part_lrrrllllrlrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrlrlrl part_lrrrllllrlrlrr

theorem part_lrrrllllrlrl : start.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllllrlrll part_lrrrllllrlrlr

theorem part_lrrrllllrlrrll : start.l.r.r.r.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d772631396bb1ad86e86e8c39d8669d9b0db360db31b39b036cc6cd61ce80e9dd19a0e9dd19860
  decide +kernel

theorem part_lrrrllllrlrrlrl : start.l.r.r.r.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b3c6c73b06e8c36c74e1ba1e8c6da3a99ad83ad86e8366e1d35b00ea6ba6b61e1c83a6b7619870fa29b8e99b43b361b83b46c7360d65b3631ad6c46d3635b1b3606b5b136366c6d8db0072bd1f06f41e8c35b19b38d1d335b1874cdb1a36c1b3633ac6366c5b3630d9b178c74b66c606cd8db1b60d9ce0d9b1b8da1b4d8d6c6b6006db1ad86e87a31b8e5d0eb61d9b03b46c7635b00fa2c6e3a6743b61b83c7631cec0d6c5b46cd8cdb074ce8d6c66d06b8ec66d0ecd86ce0074cf0d366e1d8d86d8e740d99c9b3393661ce8e9d0e636731ccd986d368da6d8035d36c3c346e8ccd9b878e61d3637400
  decide +kernel

theorem part_lrrrllllrlrrlrr : start.l.r.r.r.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1cf8cc3339d1c6763c39e0e6c6e81e3639c39d870f466cd8d9b078d8f1d806b9d871a3c66763b43a6b60e9b61c07998d6d8dd0e60dd40
  decide +kernel

theorem part_lrrrllllrlrrlr : start.l.r.r.r.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllllrlrrlrl part_lrrrllllrlrrlrr

theorem part_lrrrllllrlrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrllllrlrrll part_lrrrllllrlrrlr

theorem part_lrrrllllrlrrrllll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b636730dd0dd18ecd874d70766c3b360766c3b360db1ae6c03b361d366c1ec3b3606b636673839d81d37343359b1d1ad3636c1b3638d9b4740f466cce36670d99ae1ad8d68035d8d6ce0dd0dd186e8cd3b361b66c1d8d6cd81b66367360dd00
  decide +kernel

theorem part_lrrrllllrlrrrlllr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f458db361d8d9b0766c3b360766c36cd836c6b9b01b36335b0d9b19b360ec6cd86b58d740ec6e1b36335b0766c3a6cd80357b0ecd9a0dd439e6186b6336c366c66b60e9b361d8d9b03a6cd86b6336c1d9b0db360366c66cd8c6cd8b66c46cd8d9b0d9ce1b3981b36335b0d9b19b360db1ae1b36335b003b1ad9871e8c766ce0e9b36c0d6cd86cce70367361b339c1d8db301d9b0ecd83b1ad9836b1b39b06e839d619ad3668da6c74366c738738d681d9b1b60e9b6360ecd8766c00
  decide +kernel

theorem part_lrrrllllrlrrrlll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllllrlrrrllll part_lrrrllllrlrrrlllr

theorem part_lrrrllllrlrrrllr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ad6cc6ce61ba1cec30e9ad871e89d9b0e9b360ed8766c0eb61d9b074db00e9dd19a0ea6ba6b661c7218
  decide +kernel

theorem part_lrrrllllrlrrrll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrllllrlrrrlll part_lrrrllllrlrrrllr

theorem part_lrrrllllrlrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1aee9318ce9b661c731d9b0e9b360eb61d9b03ad8766c1d8db301d6c3b360ec6b660ec6b61ba0e6cd8766366741d99b360db36360766c3a6cd83ad8766c01ba7661c72395ad9b0d99ce0e9d983b1b661c06ba6e61b878c3d199d6c3b360ec6b660ec6b661ba039f4580
  decide +kernel

theorem part_lrrrllllrlrrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllllrlrrrll part_lrrrllllrlrrrlr

theorem part_lrrrllllrlrrrrlllll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1dd198e9b1d8cdb0766c3b360766c3b360f475b01b362d9b18e5b362366c6b61b36366c0ec66d1b36336c1d9b0e99b403d1675b0db39837a0de8706cd8cda6c635ad88d9b1b361b36366c0e99b46b6335b0766c3a6b0366c66cd8c6cd8b66c61b4d8e6cd873581b363366c636c5b362366c6cd86ce6366c00
  decide +kernel

theorem part_lrrrllllrlrrrrllllr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1bd0e34ee1ad6c1ec3ad81e8eb60dc0d9b19b631ad8b66c61ad8cd98d9d8c1b362da63665b362366c5b4c6ccb66c41ce35b1b60d9ce0d9b1b361b38d9b1ad803b39874b66cc1e8eb681e8eb60dd06b98db360d56d366c0e9b361ae68e71ce03da1b67341d6c36ce601b32d9b135b32366c5b3631b66c4365b3626b51ab66c4d6a06d363668da6c6d8d839b1cd1cd8e6c0d6c6d1ae6366c1b2d4d99b306d363668db1b1b63600
  decide +kernel

theorem part_lrrrllllrlrrrrllll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrllllrlrrrrlllll part_lrrrllllrlrrrrllllr

theorem part_lrrrllllrlrrrrlllrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x74dcc334ece687539a7381e8eb581e8eb60dc0d9b19ad86cd8cd9b06b6370d9b19ad81ad8cdb0d9b19ad83a6cd8763701b362d9b18d9b16cd88d9b1cd9b0e6c0d9b16cd8c6cd8b66c46cd8db61b600eae6874da6cd81cf607a3d60f06b5a363673835a6b46cc7336703a6cd3670758d9b1b603a6d39c1ad636366cc1d6b0eb366c01ccd8cd9b3618d9b19b3630d9b19ccdb0d1b363359b18366c66d8c6cd8b66c46cd8cdb318d9b16cd8c0d6c6c6cd8d9b06d38d6c6d81b363a69cd0d9b1cd98e6c00
  decide +kernel

theorem part_lrrrllllrlrrrrlllrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d8d3a6cd835a6c69b6366c0eb1b339c1acd9c366c6cd80d6c66ce61acd8d93666cd81d6730ea6cd8db00d9a5b398d9b06cd8b67386d8d81b3635b0e71ce0d9b1b3661b3366c06ccb6c6cd836696b6366c6c0d5cc738e706cd8d6c3666cd80366c5b3626cb66c46cd8b66c6365b3621b362d9b135b3236696cd89ad99036c6a7346b636635b1a86d34e68db1b1b63606b636c36731b360d96a6cd8b66c4369b46cd8d9b06ad36666cc80
  decide +kernel

theorem part_lrrrllllrlrrrrlllrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d369cc35ac66ce6c0eb61cd67303ad874d9cc1bd0356d8738e706cd8cdb1b3606b6366c359b38738e701ad8e6738366c5d366c0db361d63673803665b3626b6646ccb66c4d6cc86ad9b135a8d5b349ad40da69cd1b63636c6c1cd8e68e9b1d3606d368d9b1b360d5a6ccd90d9a7346b63635b1b00
  decide +kernel

theorem part_lrrrllllrlrrrrlllrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrllllrlrrrrlllrrl part_lrrrllllrlrrrrlllrrr

theorem part_lrrrllllrlrrrrlllr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrllllrlrrrrlllrl part_lrrrllllrlrrrrlllrr

theorem part_lrrrllllrlrrrrlll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrllllrlrrrrllll part_lrrrllllrlrrrrlllr

theorem part_lrrrllllrlrrrrllrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x753ad86e1d35b074d6c3c1d2e8d6c66d0ecd874ba0d9cb87a36035e8eb60f43d11d3368d6c66d83b361ccda0dc74cda1e8e9c0d9b19b3631cb66c46cd8d9b0d9b1b3606b63368d9b19ad835c76336803c667a3b360e9b60e76186d98d66b0dd0dd18f331d4d99c1d6c3b36075b0dc3a6b600
  decide +kernel

theorem part_lrrrllllrlrrrrllrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6af475b41ba1ba30d6c66b61b36335b0766c3b19b606d8ec66d83b361d9b01b363366c635b16cd88d9b1b361b398d9b0366c5b3631b5b11b36366c366c6cd803d1d6c1e1e89d369b3835b19b366c0f61d66b40eb686d9b381bd01b32d9b13c8e96cd89c365b3626d1ccb66c4ec81d363a6c3a6c74d839b1cd87366c39b035b1b31ad8d61ad8d9c35b1b306d8d636c6c36c6b86d8d803a75b0ecd83a6b60e9ad8783a6746b6336c1d9b0e9b360766c3a6743d8766c01ba6e619a3a6746d8cda1d9b0ecd81d9b0d743d1d6c06cd8cd6c366c66b60ec66d86cd8cdb035b19b61b36336c1d9b0e99b400
  decide +kernel

theorem part_lrrrllllrlrrrrllr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrllllrlrrrrllrl part_lrrrllllrlrrrrllrr

theorem part_lrrrllllrlrrrrll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrllllrlrrrrlll part_lrrrllllrlrrrrllr

theorem part_lrrrllllrlrrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7a4babd1d7306f41cc1d3d1ec1b1cc6d730dccf1c0eb98767380f47a1bd0074dbd0cd074db38c30
  decide +kernel

theorem part_lrrrllllrlrrrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrllllrlrrrrll part_lrrrllllrlrrrrlr

theorem part_lrrrllllrlrrrrrlll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x794ed1ae1d8ed073c3a6d81ab365c39c72e0d9ac768f00d7a3ad8363d1872e35b16c3b361d2e83672e1da3ad80d96cd89ab6646ce366c6b606ad9937239c6b635b00374d6c3c393b1ae1d8ed078ec3a6d80794ec6c7635b07635b0dd06b8d970dad872e0d9ae1da3ad800
  decide +kernel

theorem part_lrrrllllrlrrrrrllr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7a333ad86d9b073d06f438366c5c6cd8b61d3635b16d072e35b170ecd874d81b32d9b1356cc8d9a6cd8365b3626b991b38d9b1ad803d875b06f41bb0c74cd6c35b19b3983ad874d9cc0eb61d35d07a3b601b362d9b18d996cd88d9b1b636c0d9b16cd89cb5b11b6368d9b1b360366c5b3626ccb66c46cd369b06cd8b66c4d96cd88d9b1b4d803cb1d9b0e9b360eb61d9b03b1d6c1d35b035b16d86cd8b6c1d366c35b1b81d366c35b16d0ecd874d9b006bd1d6c1ba1ba30ec6c6cd8cdb0766c3a6cd81b66c3a6c3b361d9b01b362d6c366c66b60d9b19ad86cd8cd6c0d9b16d86cd8b6c1d8d9b0d6c66d800
  decide +kernel

theorem part_lrrrllllrlrrrrrll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrllllrlrrrrrlll part_lrrrllllrlrrrrrllr

theorem part_lrrrllllrlrrrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x74e761ba1ba31b35c3b1b0e6c7635b00d74d730e346ce5c3c75b03c6c74db0365c6ccb61ae359706b365c3b1b00d7635b0dd0f461d3b0cd3b361d9b07a3ad81b6366c374035d35b0dd0e473b0cd3ad8761e3b41d8d8dd01d36e8cc0
  decide +kernel

theorem part_lrrrllllrlrrrrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllllrlrrrrrll part_lrrrllllrlrrrrrlr

theorem part_lrrrllllrlrrrrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x776924
  decide +kernel

theorem part_lrrrllllrlrrrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllllrlrrrrrl part_lrrrllllrlrrrrrr

theorem part_lrrrllllrlrrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllllrlrrrrl part_lrrrllllrlrrrrr

theorem part_lrrrllllrlrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrlrrrl part_lrrrllllrlrrrr

theorem part_lrrrllllrlrr : start.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllrlrrl part_lrrrllllrlrrr

theorem part_lrrrllllrlr : start.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllllrlrl part_lrrrllllrlrr

theorem part_lrrrllllrl : start.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllllrll part_lrrrllllrlr

theorem part_lrrrllllrrlll : start.l.r.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d8d8d2d39c72e46ce46e4e85a8e559b4ab0da6ab44b55b389b32d9b11b359b606ab35a5a1aad5368d69c1ac6ce6368d99b3619b360d731ab5a1ccd9b1b0e5ae6035a6d1b4d5ad03671a5b1b36363663399cc1aace55a0e71b1a1ab58ad8d66d456a874ad4b56a9b45624
  decide +kernel

theorem part_lrrrllllrrllrll : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrrllrlrll : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad935ad2398d6c9ad6473a0e6d19b8c2d9c6cc5b38d9c26c6ccdc68b99a6e36135b21acb5a4e35a9c1b38cb671b384dc6c745ce36371b08d5a6b2e672439ad876068d69aad946b54731b638e617332e71b1399a5cd8d88d69b2e439996ccd26b590d56cc9b1ad4da0d0
  decide +kernel

theorem part_lrrrllllrrllrlrlrl : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cce62d9c6ce1366d8d8356cc5b1b3366c2d835a5ab6626cd686b53a0d696ccd989ad9c1cb98b666ce1366d8e06d2d6936c8d6972e626b5a0358d9b1ce1b3637066cd8db06ce366c366c6cd835b361b6c07334d99b38366b835c9ccd9b06b5a35ad807334e71b0b66d0d9b1a6cd8d9b067334e71b03665a6cd8d2d681cd8d8e6c6c2db1c366c6cd86cd8d9b06cdb1b03671b86cd8dc19ad8d873366c3671b360d6d86db00d9b1ce3616cd8dc39b1b09b638d9ad1b3681b8d8dc6c2da70d9b1b386cd8d9b06738d6366c01ad8d369c0
  decide +kernel

theorem part_lrrrllllrrllrlrlrr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4b666cc4d6b435a5b336626b5a0d96b49b51ad2d6936c835a5ad26d46b4b99cc4d6b41b2d9368d96b49b503639c6c6e3616d8e1b36366c366c6cd836b06cd8d8e6c6c2db1b0d9b1b361b36366c1b366c6e01b36366c2d8d9b1cd86cd8e705b38371b1b3616b46cd8d9b0d9b1cd82e71b1cd806cd8d9b0b98d9b1cd86cd8e705ce360dc6c6e3616ce1b36366c366c6cd83366e1b360366c6cd85b36366c26d46cd8d9b0b9c6c6e361359cb406ccd90
  decide +kernel

theorem part_lrrrllllrrllrlrlr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrrllrlrlrl part_lrrrllllrrllrlrlrr

theorem part_lrrrllllrrllrlrl : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllllrrllrlrll part_lrrrllllrrllrlrlr
