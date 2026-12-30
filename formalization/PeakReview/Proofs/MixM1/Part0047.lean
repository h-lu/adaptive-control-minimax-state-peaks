module

public import PeakReview.Proofs.MixM1.Part0046

/-! Mixed root 1, leaves 923143 through 942602 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllllllrlr : start.r.l.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3636366c366c726ce366c0eccd91d9b19b303656ca4ba751da1b2738f4b690e99d6a076c6c6c8ead363668da6c6cd01d9b1b1b360ecda36c366c06ce2d98e9e504
  decide +kernel

theorem part_rlrrllllllrl : start.r.l.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_rlrrllllllrll part_rlrrllllllrlr

theorem part_rlrrllllllrrlll : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllllllrrllrl : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b34d5cc9ad4359b360d69d32e99357286b366c0d66d361ad9a1acd6935b340ec6768ec1ad8e35b1b5a05b36366c36c66cc26d4d5d3235a91b6335b1b60d99c6ccd60b666cc6cd84e5cc5ad4872e9c3730d9a6cd86b61b36366c369b06cd9b0d6cd83669b361acd9b00da7633b1c36c66d8ec02dac746d9a3ac1d38e741b363366c6366c37286b935c8d666cd86b3358d9b010
  decide +kernel

theorem part_rlrrllllllrrllrrll : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x798ec366cd86b66c0ec746b668eb0366c6cd86cd8d9b06cd8da9b50d9b1b3681b36366c366c6cd8366c6c9b36366c03a71b5a3b072e9d06cd8d9b0d9a6cd8366c6cd86cd8d9b03669b361acd9b06cd8d9b0d9a6cd802d9a6cd86b366c1b36364d69b3606cd9b0d6cd835a6c9acd41de30cd9b0dcb9874d86d6c84fa63cc1e1793c8d9b0d9ccd9c36086b66c36cd0d66cd86b66c0dad1d86b4dad0366c66cd8c6b361cadcb98d8772104
  decide +kernel

theorem part_rlrrllllllrrllrrlr : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd6ce1b366c0eb98399b386c6cd86d4db0366e70d86dce1b906cd366c359b360366c6cd86cd86cd8d9b0d9b06cd8d9b0d9b1b360d9b1b36a1b36366c03a676386d8cd6b61b681b363366c6cd8366c66cd8d9b00b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1e49b36366c06cd8e8d98dc6e0eb4d686a1b363c366cd86b66c0d9b1b61ad366c366cd80d99c9b33661b36366c04
  decide +kernel

theorem part_rlrrllllllrrllrrl : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l (by decide +kernel) part_rlrrllllllrrllrrll part_rlrrllllllrrllrrlr

theorem part_rlrrllllllrrllrrr : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad368dad1d616b66c36cd09d38b6b1d84366c74e2eb1d1395d38835729ac6b66c35b34359b361ad9b036cd1d61ad4da09b3636b4746d9a3ac1d38e7410d9b1cae9c4d7286cd35a9ad06cd8ec746d3874e39c135a72e70da20
  decide +kernel

theorem part_rlrrllllllrrllrr : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_rlrrllllllrrllrrl part_rlrrllllllrrllrrr

theorem part_rlrrllllllrrllr : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_rlrrllllllrrllrl part_rlrrllllllrrllrr

theorem part_rlrrllllllrrll : start.r.l.r.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_rlrrllllllrrlll part_rlrrllllllrrllr

theorem part_rlrrllllllrrlrl : start.r.l.r.r.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllllllrrlrrl : start.r.l.r.r.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b35a6b435b360d9a6b4d686b369b035b361b6686cd9b0d6cd035b26b646b535cc86d35a8d9ad41ccb6c713a7175a3ac236c6e1b363366c6cd8136a6ae51adc486b4d68d6e26b90d69ad1ae9935b20e574e26b51ad8d730d9a6cd86b366c0e9d1b366c35b36026b535a3b1c6b6c3b0763a36cd1d6040
  decide +kernel

theorem part_rlrrllllllrrlrrr : start.r.l.r.r.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d69b43669ad36835a6c6cbb1d135d3886cd8d5d389ad0366d361acda6c1b34d69ad0d69ad3680d726b46ba744d6c86b64d68d7389ae7441d3a2d99b361b3366c13716cd9c366cd82366cd86cdb06cd8d9b0d9b1b3606b635cc366c6cd86cd8d9b0136c6e16cd366c359b3609d3a2d6cd86d9a11b6370db1b1b360d6cc6cd9b06cd8d9b0d9b1b36021ad368d9935a6d1b63236d8db06e9d05d3a366cd86ccd9b0366b66366ce026cbb1d6135d388e9b61b38d9b0d9b1b360738d9b361b366c040
  decide +kernel

theorem part_rlrrllllllrrlrr : start.r.l.r.r.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_rlrrllllllrrlrrl part_rlrrllllllrrlrrr

theorem part_rlrrllllllrrlr : start.r.l.r.r.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_rlrrllllllrrlrl part_rlrrllllllrrlrr

theorem part_rlrrllllllrrl : start.r.l.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_rlrrllllllrrll part_rlrrllllllrrlr

theorem part_rlrrllllllrrrl : start.r.l.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad4ec65ad68e2366cd8ad9b190d9ad46cd8356a6d8e2d6c7446cd8b66626cd6a366c0e9c5d63a26ae9c46cd366c35b0b66c6cd86d361366cd86b66c16b4d9b0d66cd821ab94d68e996d8c9b668e8b5b361b610758e8b6b47584e9c5d3a2366c6d86cd86cd8cd9b06cd366c359b360d9b19ad304e574a6ae51b6336c760d6c66b36c083a66b98d8d366c6cd8366c66ce39c0cb6c6c6cd86cccd99b30766c6c3acc1ae535a10d9b1b361b36361b36366c366c6c1b36366ae50d9a6cd8366c6ce574a1ad366c06ccd98d9b0e966cd8c74b3602
  decide +kernel

theorem part_rlrrllllllrrrr : start.r.l.r.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a366b64366b46cd835729caec646ce65b36321b35a366c0d69b46b64d686b4d68d6c9ad906ae9935a36c716b4d9b0d6d8274e8b5b361b668435a6b472bb193a65d68e880d9b51b361b36361b363366c61ae64d73a2366e336c6c136a6b991b9236c696cd8d9b09ad98d9b60b66c6cd86cd8d9b046d8d8d9b0d9b19b36366c09b536c716d8d8d6c235b3890366c6cd86d8d86cd8d9b0db1b06cd8d9ad0d9a6cd8366c6cd6a1b34d9b01b36364d6a6c6cd8d83666c9ab5336602
  decide +kernel

theorem part_rlrrllllllrrr : start.r.l.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_rlrrllllllrrrl part_rlrrllllllrrrr

theorem part_rlrrllllllrr : start.r.l.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_rlrrllllllrrl part_rlrrllllllrrr

theorem part_rlrrllllllr : start.r.l.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r (by decide +kernel) part_rlrrllllllrl part_rlrrllllllrr

theorem part_rlrrllllll : start.r.l.r.r.l.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l (by decide +kernel) part_rlrrlllllll part_rlrrllllllr

theorem part_rlrrlllllrl : start.r.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6673c0bccd399cc13cc5d48da6c6736c36d81b636370d69b361b366c05b3639366c6c89d8cdb18b0f387617666cc3ad09e70ec2ecce61d9b0474e8db361d60d9d8e8366cd873361b368d9b0d9b1b06b98d730da6d1b4da1b36366d00d731b61ce336d1da0d9b1a6d3635b6008eb169b1c75a3b0b993b361723719b8dc1b36364d9b1b360738e4d99b306b66c490
  decide +kernel

theorem part_rlrrlllllrrl : start.r.l.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d9b0eb60b993b34d9a172371d87386cd8e4d9b1b360738e4d9b21ab6524f196c9da38b646ce70e6738366c6cd86cd8d9b035cc6b9c1b36366c366c6cd80e71ce1ce386cd8738e639c73830e6761d386cd8d9b0db1b06b9c36738366c6cd86cd8d9b01ce39c39c738366cc6cd808
  decide +kernel

theorem part_rlrrlllllrrr : start.r.l.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d731ae60ed8db02ecd8766c13ae635cc1ec74179c6730ece718235cc6b986cd8d9b437386d86cd81d3a399b4d86ccda6d01b36366c35b1b0d9b1b361b36360d99b361b38d9b06d368d9b4369b46cd806e38db1b61b361b4d83a746d8e366d0da66cd80d9b1c9b4d8da6c1b36364d9b46c6cd8d804f4e87985d9b0ed09e70ec2ecd875a11b35b1ae60e6d36c0d6cc6b661b4d8da6d0da6c6d3681b636c3666d361b3369b40366b6635b381b36c7606b670d6ce0da6d1b3686d368d9b40db1b61b38da6d0d9b1b4da008
  decide +kernel

theorem part_rlrrlllllrr : start.r.l.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.r.r (by decide +kernel) part_rlrrlllllrrl part_rlrrlllllrrr

theorem part_rlrrlllllr : start.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_rlrrlllllrl part_rlrrlllllrr

theorem part_rlrrlllll : start.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l (by decide +kernel) part_rlrrllllll part_rlrrlllllr

theorem part_rlrrllllr : start.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c35b638dc39d8736c05d99cc279c6c2f291ccdb0dc366c6cd86cd8366c66cd8d90d6ca48d9a7668b361d0d9a6cd86cd366c1b34c366c6cd86cd8d9366c6cd8366c6c9b36366c0d99b26ccd90d95b3624b66c6c9b36366c1b36364d99b36074c6cd8cd9b1a3a11cc6cd3a59b0d9a6ad52cd8360
  decide +kernel

theorem part_rlrrllll : start.r.l.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l (by decide +kernel) part_rlrrlllll part_rlrrllllr

theorem part_rlrrlllrll : start.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b34d69ad0d69acd60dad1d0d69ad3586b4d66c1b4e0eb1d1763a274e2e9c46cd8d69ad0d69ad35a0d9b1ab9935a1ad35a6b40d69ad35a1b35a6c1ad35a6b435b3602732e64d5a359b35a1ad9b06cd9b0d6cd06b66c36b435b346d60474e2e64e65a8d9a732e9c4d7286b35a9ad06b4e9c74e1cce44d6b4d21acd6935b360d6b49b5904d56a6b66c36b436a75836b4761d4e821ad34b5b361b5a1ad9a36b41b58e8dad1d8135a6b4758e8ec743a71d38235696b668dac36c9b50da746d4e826ad3a71d38738e440d9b346d68731ad68dad0e61ad35a36cd1d86d68e87638e9c1359ac6ad4d96a0d69d8e398e9c7226d56a0d69ac73398d689acd8d691ae56a4dac80
  decide +kernel

theorem part_rlrrlllrlr : start.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46b4d6835a6b46b4d686b3635a6b40d69b46b4da1b3635a6d06b4d635a6b4366c6b4d680d69ad1b63b09ad35a36c7611ce2ec744d974c8db1b61b38da6d0d66d3681d3a366cd86b69b01357326b51ad8f30d9b3686d9b03a746d9b0eb021ab9c4d69b47388da696cd6c760d9d3a09ad35a3676386b9840d9b1ad35a1b36359b06cd8d69ad0d69b3606cd8d69b4366c6cd8366c6b361ad366c06b4d68db1b44d69ad1ab535a0d69ad1d8e3ac70e674e09ad35a356a6ad40d69b46c9b4da351ad35a35b1b44d69ad1ac80
  decide +kernel

theorem part_rlrrlllrl : start.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l (by decide +kernel) part_rlrrlllrll part_rlrrlllrlr

theorem part_rlrrlllrrll : start.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d9ac36b43a70d66b3586d68730d9b1b1b361b34d8d6c1ab5356a366b632d6c64366b46cda0d56a6acda65d286ad9b00
  decide +kernel

theorem part_rlrrlllrrlr : start.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68dad1c5d6389d38ba64359a9ab4d5a0d74cb94e651b56a0d66b1ccb535a1ad35a6b41b55a8da8366c696cd8d26cd366c35a6c2d69b361acdb046cd8d9366c6c89b36c65b4c8d9b06cd8cb5b19359b361ad9a16b668dac2366c6c9b3366c136732d46cda81acd9ad0d6cd82d9b361b6684d6cd1b5a16d68eb08d9b46cd86cd8d86cda366c366c6c1ad35a35a9ae64366c6cd6835a6b46ad4e574c86cd8d9ad0136b4745d63a274e2e9c46d8d8d4d9a6cd86cd9b036c6c6e1ad366c366cd808d6cd1b5a16d68e89b58e8ba711b36366c366c6c366c66cd8db035a6b46ad4e996d8c86cd366b41acd3b19b3135a6a09d38b94e65a8d9b1b1b36386b4d9b0d6cd8359b5a040
  decide +kernel

theorem part_rlrrlllrrl : start.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_rlrrlllrrll part_rlrrlllrrlr

theorem part_rlrrlllrrr : start.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d7326b6435a6b46b4d6835a6b4758cb6cd1c4e9974e21ad35a356a6ad40d69ad1ad4d686b4d68d69ad06b4d68d97326b50d69ad1ad35a0356a6cba646b926cd5b2366c1cd8cb66c69399b361b3616cd8d9b0d66c2366c66cd8d9136732db191b3606cb64d6c8d9b6386e704d97326b646cd9b08d731b985acd9ad0d6cd826d3a2d6cd87584738d9b0db1b0d9b46cd86cd8d8366ce1b36706d368d69ad0d9b1b36809d638b6cd1c4e9974e2369b1a736c36c1b63634d69b361b36c040d69ad1b35a1b36366c1acd6366b435a6cd81ad3635a6b4366c6b4d68366c6b4d686b4d66b01b3636366c366c6c6cd835a9ad1ab365b21b35a366b06ad4d5a8d9d32db190d9ad1b3600
  decide +kernel

theorem part_rlrrlllrr : start.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.r (by decide +kernel) part_rlrrlllrrl part_rlrrlllrrr

theorem part_rlrrlllr : start.r.l.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r (by decide +kernel) part_rlrrlllrl part_rlrrlllrr

theorem part_rlrrlll : start.r.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l (by decide +kernel) part_rlrrllll part_rlrrlllr

theorem part_rlrrllrllllllll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlllllllrllll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1e6c783b33660eccd98766740f474f20ecce9c6c3741dd1ba0764e3b03da6cd83b339c60db61b35cc0eb61ba706cda36e80ee3707666cc1dc73683cccd9b181d99cc38ecd86d6b1b401ad71b9c1b750ee06e70db83b1c1d9b0dd30d786d59ad80dc9b986d66c373800f3b0e6d839c730799b361b366c1ccd81f1c72ce6c6473639996b078e3d870e71cd80ed8d59ac366c6cd839b1cd86cd803cd8e6c1d999b3b0d981d9b30ef481e8e9c1d38ec33b38ec761b07ad8c1db26e6076638ec07c738736c1ce3983b363366c6cd86cd803566b9353535174a752b46ad46d4d5ad2366366a6a366d51b346cd8d9a0b56a66cd968d61ad6684f2669a9b5a4e8d359a16ba564e2356cd315a9d2b40
  decide +kernel

theorem part_rlrrllrlllllllrlllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1afa1c373398763b8dc07d07339c3666cc6cd983b1e1e71b4d83b3700d6c7338d99cc1b3366c3cd8e6c1e6c7636003d86f339819ec783ae70799cc6ce603d3c1ec3cce399cc01d9b18ecd83b3630f4783b3366c3666cc1d9b1b3981d9b19b0766c786ccd983b361d9b03b36366c3600db663a79c780c73799833cd8c766c1d9b187a3c0365acd626c6cd86adc6c4d6369b05ae94da364d6b29ad46d3889b3398d9b1b30b659b2d446cb4e65b22d9acb135ab16a1b5358d69b4366d46b4da0b5a9ad51b3a89ad35a366c44d9b1b361b36366c1732d935a9b474cc23996c9d8b916ccb5366c5b226ad365a8b56cd140
  decide +kernel

theorem part_rlrrllrlllllllrlll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.l.l (by decide +kernel) part_rlrrllrlllllllrllll part_rlrrllrlllllllrlllr

theorem part_rlrrllrlllllllrllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7a2d9b46cd686d3616b4d68d9369b47226ad399635a6c369ab46b4da0b5a9ae51b326b4d68d9b111b35a34d98b59b13996a74b45ab359621b3632d999369b46cd686d3685ad35a364d9ad1b2236656cc9cb4d8b659ac40d78f09f13b363066cd8d4d9b1a8b56a6c4d66a69b363668d6685d528d5a6ad0d9b16b49b6366c3668d9b1b30b6699b31aad446b4d695a80
  decide +kernel

theorem part_rlrrllrlllllllrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.l (by decide +kernel) part_rlrrllrlllllllrlll part_rlrrllrlllllllrllr

theorem part_rlrrllrlllllllrlrlll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab662b5a5363668e669b4b33615b3629ad8ac6b52b360
  decide +kernel

theorem part_rlrrllrlllllllrlrllrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e6c66cce6c0ece1e747380eccdc6c1cf6c603b8c7661d98e0e7a1dad8db03b66c6b601d9ad359b0d69ace01cf43b03ce339c61e9d1d3b01e674c3c67607d383dac6d680f61af3a01e719cd83ce360f33a61e7474e80ecd87cc1ec3e9d006b9c4eb6635b341d3566b36681e743cd80eb6359acc35a73560e9b86dc03db1d07b363b01ed636b40f5b346b668075a6cdb06b4d66b06b6366c35b1b359800
  decide +kernel

theorem part_rlrrllrlllllllrlrllrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4db19cd8e6c0e6673398771e0ee39c037631b2de183cd8f076673607a6b61cd9b03b363b34366c740766730ecd83da3b0d9b1d81ecd366c36c01f1c3ccf03b3398766c0366ccd986b666cc1d8eb98d73039ad9b01b66cd8760dacdb380ec75cc6e81cecdb00767386cd9c0e5cea3671d40f36c36d81da3366c0f63b30f31d981ead9a356cd8072e71ce0e6c787a9d403b98ec1d9d1ac1f1c3b3607c75a1b36383db34740f38e741f53a800
  decide +kernel

theorem part_rlrrllrlllllllrlrllrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_rlrrllrlllllllrlrllrll part_rlrrllrlllllllrlrllrlr

theorem part_rlrrllrlllllllrlrllrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x766c746cd8e0f58ea3b3476680eb6335b1c1e2d9d3a03a753a3a743ce83b1d80ecd8d9b0d9b07b1d86c1d6c71ad8e0f58eb0ecc75a01e71b0fa60f3a39c1ed4db003a7a6ad60eda83b87607a6e1d361d8f01dad8da1b5a6d075a9acd9a0f356b403ad398d9cc3a735874db003e707a1b38d9ad86370f1e1b0d6d86e63c35b06b69b611b8e3396e839b807336c673639b039b19b339b0771c3b8e6c035b62738b7860dc71b1ccd86b4b6d435a5b83a5b1d2e0e5b1ad878e00
  decide +kernel

theorem part_rlrrllrlllllllrlrllrrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74e366c39c6cd83b1ccd99b3078d9ad60399ce33661b366cc1d8d6b36703c6cd9b00dccce71c1b98dce0d9d381e674c3b1d86cd81d38d9cc39c6cd86cd87839c71b366c366cd8306e66ce1ccd9c0db61e1d3a8e9d603cce61b9c3ce0d9b80e5d3a3a7606cd8cf35a81e38d9b8366c6cd86d8db07600
  decide +kernel

theorem part_rlrrllrlllllllrlrllrrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8e8e719ce30e71ce339c60f4e879c6ce1ce371b01e70d9b3a399d00e99ce366c39b0738e719ce307a63ccd9c39b03ce1b67386ce7003b38d9b0d9c6cd81adc6c75a1b8dc3b3601b6c6cd86d8d9b03b61e1d3a3cc75807b34758766c3b340f6a6ad680d74e3ac75073633b8079c6cd86d8d9b03ba370ecd8366c7603b6366c36c6cd81af31d9a1b363b3600f66c3b0d9b87607b33635b01eb4766875a3b3603d5ad1b3366800
  decide +kernel

theorem part_rlrrllrlllllllrlrllrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_rlrrllrlllllllrlrllrrrl part_rlrrllrlllllllrlrllrrrr

theorem part_rlrrllrlllllllrlrllrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_rlrrllrlllllllrlrllrrl part_rlrrllrlllllllrlrllrrr

theorem part_rlrrllrlllllllrlrllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_rlrrllrlllllllrlrllrl part_rlrrllrlllllllrlrllrr

theorem part_rlrrllrlllllllrlrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_rlrrllrlllllllrlrlll part_rlrrllrlllllllrlrllr

theorem part_rlrrllrlllllllrlrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b5bb1d8373b01b731e9d00dadce1e7037a70f38036766c37381b738e701bb0dd83b636c1e71d1ce3079c3b39980f1c6cd873c366c1e63d8ce60f387999ce3006b7386c35b9c37380d9b1dc35b360f1ae06cd8ee1b66c1d8db400deb60e36e66c1dad807ce0ce673336730798f33399cc06e4e79035b9c37381b7339c073a366c363b87666cc1d8dad80e66ce61ccd9b0763b3360ec766b000d69b345b34d9a274b51b4b6a4d86ccd8d9b1b30b666c6cd8d984d5ad16b528d66cd16b366272c0
  decide +kernel

theorem part_rlrrllrlllllllrlrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_rlrrllrlllllllrlrll part_rlrrllrlllllllrlrlr

theorem part_rlrrllrlllllllrlrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x771b83b333666cc0eccd987666cd80f474e83b33a746c1de981dd1ba0764e39c0ece70d9ce0766c746cd8e0771ba0d6cd81d9b0fa703b361ee01dc70ed8ce60ee3741d9c71b38c0eccd98766c1d9b0f9807b31d98758ec0f56a6ad80f9c1aeda80f4da9d0e7383ba1d80f38d87b6307a75873a0f5b347601f26e91b6b4743a6b35a00356a969b0f327661d93867666cc6ce36703d38d8e9d1d3a03d3b0e9d80ecce61d9b073d01d8ec33d3d3a0e9dc0769d361b4e6c076d1bc83b68db401aad96a38ea4ea583cc79c1d998ecd81d99b360e7a0793ccc3b270764e39c33b363cc1e9e907cc6b6701d9b0e39c06ab58b3474e39c33b1d87c0d66b1c6ad89ad52c0
  decide +kernel
