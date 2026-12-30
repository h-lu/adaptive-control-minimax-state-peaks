module

public import PeakReview.Proofs.MixM1.Part0037

/-! Mixed root 1, leaves 745773 through 765434 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6d8f0e70d9ad1cda1b636c0da6c6d361b1b3366c366c6cd835b346d9b035a6c6b4d80d9c5a6c6cd8b39961b36367166839c6c6da3b0f1c1b3639b0d8d6b1b1ad361cc1b3635a0d9b31b3636c761b06cd359a365b306cd6366c6cd8356a6b40
  decide +kernel

theorem part_lrrrllllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllllllrll part_lrrrllllllllllrlr

theorem part_lrrrllllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d9a2ec4ed17623b169d98bb10d69b36686cd6b06cd68e6d05b3366c6cd835b3635b035b1b3366c1ad359b3408d69e2d1acd686da3b0dc782ecd87586cd68d6d043669762ec4d686cd2db1b61b11acb9693665ce3620d69d2d1acd61acd9b1b360b5b3635b04da69b36366c16b366c6cd8235b3635b05da6c26b66c6cd82d6b636841b36366c3ac7475a6d0ecd05d2ecc7608758ba4f1788e969d2e90da6b586cd686d8dc16cd9b1b360d6cd368369b1b3608d66b1b361b68ed0e70bb34761b63b040
  decide +kernel

theorem part_lrrrllllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllllllrl part_lrrrllllllllllrr

theorem part_lrrrllllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllllllll part_lrrrllllllllllr

theorem part_lrrrlllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69b3668366c6cd6835a6c6cd86cd35a0d9b1b1b1b34d86cad50d9a731ad16ccd9b0d6cc26ccb991cce6398d9b0b666c472b4d568369ad986d35ac1cda36d06b668d9b1b636c360d6b1b34d9b0369ad986d35a81b366c370d9b361b0e70d9b1cc7361b36366c39b506cd363636cd86c06ce2e7135639c6e16cd89b362e50d59b1b32d9935603669cc6cd86b4d8d58d9a1b34e71b0d9b1b36366c360d9a72b4d86ccd9a0366c71b36363561ad34d686b398d9b1b33636c35b61b60366b46b4d9b01b2e9d86b4ec1ba0d69a6cd8d81cce639c6c399cc366c6c730d95b286cd8d8d92d9a4d69ad16cd88d55aa3556a986cd8e366cd8783669ad1b0e99d30d566a6a6a0
  decide +kernel

theorem part_lrrrlllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab66c2d6cd8d6c1365b3616cd9b1b3608e97648d9b1b1b3616cd8d8d9b09aab6543b4d85d6275b1b42ed344758ba4ecc5d21b3635b0d9b1b360b69b1b36366c1366c6cd86cd8d9b05b36368d9b1b3608da66cd85b3366c6cd826b636366c2da6c6cd8d9b040da66cd85b3366c6cd826cd8b69ad11d92d6b11ad36366c359b0b655aa1ad9a6b60bacd84db45b688ed3617662756c2eb4435b31b3366c1ad4d99b341b3639b05ad8d8d9b0da6c6cd8d9b035a6b1ad35820
  decide +kernel

theorem part_lrrrlllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8e8e635d8c366c6cd82db1b1b36366c135b31b34d9b05ad4d99b3423749b1b36366c16ccd9b1b3609cb6368d9b1b360b69b1b36366c10d9b1b361b36399b05b36366c366c6cd826b3668d9b1b360b5b31b34d9b046cd8d8e66c2d9b1b361b36366c1366c6c6cd85b36366c366c6cd820d66cd8d9b05ad6c6b609b4d6b0b66b446b5b1b42ed361366cd8d9b05ad69b421ace668d9b1b360d6b1b34d9b035a6b3661b4d6b03366c6cd86cd8d9b05b3635b0d9b1b3609b3366c366c6cd82d66cd1b36366c1039b45cda26b46b5359b342d69ad984db16e21cda39b439c354d69ad1ad35b306cdb0686e2f135a366b45b35a272e43c786c66cd68d9ad0f1c20
  decide +kernel

theorem part_lrrrlllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllllllrrrl part_lrrrlllllllllrrrr

theorem part_lrrrlllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllllllrrl part_lrrrlllllllllrrr

theorem part_lrrrlllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllllllrl part_lrrrlllllllllrr

theorem part_lrrrlllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllllll part_lrrrlllllllllr

theorem part_lrrrllllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllrlrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1dd8e1bb4740f4d83699b363b0d8ec761b06cd9b1d8cd80ee938761aec761d8ec1d2ec7603ad8da036c761b1b363b0d86ce6367306cd8d9b0d9b1b36073398d9cc39c7386f0dc371b80d9b1b361b66c39c73806e3639b0d8d69d86cd366c0d9e387383b1e1b1d8ec361b398d9b0366c6cd87d1c3679c0e6c1b36366c399b361cce600d9a6b0ec675b1b43b4d81aecc7606d8d6c366c6cd8369b61b36366c0d9b1b361b8dac1b36366c366c0d6c6b61b36366c1b4d8d9b1b3606cd8d9b0d9b1b360d9b1b361b66c018
  decide +kernel

theorem part_lrrrllllllllrlrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8b93a6d1ad8d6c16cdb1b608e73a17626e4da366c6cd82d9ad8d6c10e73a1e1ad8d9b0d9b1b360db1b61ad8d9b0173a369c39ba0d9b1b361b361ad8d9b0d9b1b360235a770bc46b4ed3685d886b71b636c1ce740bc66d8db0d6c6b60e746d8db010
  decide +kernel

theorem part_lrrrllllllllrlrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrllllllllrlrlll part_lrrrllllllllrlrllr

theorem part_lrrrllllllllrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6dce8760b969b36c6d82dce84399ce8db1ad8366d36c05d8cdb1b61ad8d9b073a36c6d808da5bc626ec70b73a743b043b1e1b36c366d81dc3b0e66cd8ec761cd8db01b366c733601adb0d9b360db1ad6c0d6cd86d9b06da360d6c6b61b36366c1b636c366c6cd81b36366c366c73360d9b1b361b36366c01ad35a39b41ae6d1b8399ada6d83b36039b61cda1b636369b074e8d6c6cd8366d8db0366c6cd86d9b06b4d9b0d80d9c0
  decide +kernel

theorem part_lrrrllllllllrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllllllllrlrll part_lrrrllllllllrlrlr

theorem part_lrrrllllllllrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd68d9ac35a72d1ad3b1720d6c6b61b35a366b40d69d8b46b4d687369b60bb84da6c6cd8d9b05b35b1b3608d6d8d6c1769b09acd9b1b360b5ad8d6c106cd6366c35da6d0f305d8b4ecc5d880d9b1ad86b4f345d235a758b41ad8da359ad1acd606b358d9b0eb63685d989ad9b1ad82ed3684769a2ec4eb63685d988366c6b61ad3b168d69d2d00
  decide +kernel

theorem part_lrrrllllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllllllllrlrl part_lrrrllllllllrlrr

theorem part_lrrrllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllllrll part_lrrrllllllllrlr

theorem part_lrrrllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ace70b9b361b1cd66c1b36139b3985b3636d86ec0d9b1b3608d674e1733635b0d9b1b08e6746d8e1b36366c366c16ad948d99b1b3361b4d8db1b06ad8d99b06e361b36363c6e1b05b363b1b361d8ec0d9b1b360d9b1b361cd8da39a6c09d8cd8d6c366c6c2d9b1b361b36846e3636730e6e61b60f86e1e370798dd06d8ec743676380cd95ce290
  decide +kernel

theorem part_lrrrllllllllrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x74e366d0e71b3639e1ce39c0366c7361b361b363c71b8f0366c738e70d80d99cd9c6c36a1d8d6d0ecd87366b40f31b2d9b03a71d380d9b1b1b361b363636c1b2b9943a7196cc9b3639c362e6b61e11cce32e66c69a46d4e8366b6366e3701b66e606ce6730d9b1b360d9b361ad366c06ce66b4d8db073359b1b36039bb1d835b63b00ec761b636c1e9c3cc35ad366876cc06cd8d9b0d8db1b1b361d381e38f1c3a6763b0366c6cd8d9b0d806cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b86cd8d9b0dc0d9cc6cd366c39874e3706cd8d9b0d9b1b39c073363b1c399ce0d9b1ce39c1b4e71ce006ad9963665a6cd8b0e9ad580
  decide +kernel

theorem part_lrrrllllllllrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d33670b66d36c1366c6d66c1b3616d8d6c366c6cd82359ce16cd8e6b360d9b08e671b386cd8d8d9b05cad948ec5c9d368d6c6cd82d9b636c11ce9b42ec4db1aec781b36366c174da35b1b36086ce9b60db0d9b1b361b36366c1b636c366c6cd80ba71b386ce9b41b3636366c366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrllllllllrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrllllllllrrrlrl part_lrrrllllllllrrrlrr

theorem part_lrrrllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllllllllrrrll part_lrrrllllllllrrrlr

theorem part_lrrrllllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b35a359ad0ec9766235a35cc5ba37436366c26b435a6b46b58ec35a1b9d0bb1359ccd8e66c176c6b608f4c5d89ad9b1b0bad8da103ba31769b09ad98bad8da11ae91ba37434d9b0b66c6c6cd84d6aa1d8b4ecc5d235a74b4369b1b36366c16cd9b1b3609ad8da366c6cd82d99b36366c11ab666c2ecd8d6c13666cd85ad9b1b36080
  decide +kernel

theorem part_lrrrllllllllrrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1da6d0bcc4d6cd8d6c1769b08ecc5d2769b0bb310dcc6f186cd8d9b05ce8d6c6b609b63b0d8ec761b0d9b1b360b66c6b61b36366c11aec743748d9b1b360b669b36366c13b1d1b1d2d86cd8d9b05ad8da366c6cd820
  decide +kernel

theorem part_lrrrllllllllrrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4d3b1c6cd8d9b0763c366c6b602d9ad8d9d8ec04d7631b46cd8d9b0d8d9b1ad86c16ccd9b1d8ec3608d9d8ec366c760e9d1d8ec05ec5d8ec1aec609b3366c761b1d3b0d82d6cd8ec66c10ec71b36366c1b743b0d9c6ce1b1b68d81b36366c16b9b1d8399b3636c0d9b1b3609b36366c36366c6cd86c6da361b0e673878e39c0b66c6cd86c6cd8d9b0d86cd8d9b046cd8db0db1b1b360ec6ad8366c2ec71b3635b0763b0ec7606cd8d9b04db1b1b361b1ab6366c1ce3616cd8d6c363b1d86c366c6cd820
  decide +kernel

theorem part_lrrrllllllllrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllllllllrrrrrll part_lrrrllllllllrrrrrlr

theorem part_lrrrllllllllrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72d39d36c17708ec5c9add8e1ae9d02ed3684373a17626d3730e66c738d82dc6d8d6c11ae62dce84d73c1b86cd85b4dcc399b1ce360835a72d1ad3b1686b4dd3685d88f169b8db1ad82dd36840
  decide +kernel

theorem part_lrrrllllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllllllllrrrrrl part_lrrrllllllllrrrrrr

theorem part_lrrrllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllllllllrrrrl part_lrrrllllllllrrrrr

theorem part_lrrrllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllllrrrl part_lrrrllllllllrrrr

theorem part_lrrrllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllllrrl part_lrrrllllllllrrr

theorem part_lrrrllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllllrl part_lrrrllllllllrr

theorem part_lrrrllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllllll part_lrrrllllllllr

theorem part_lrrrlllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d66c35b235b361ad436c6d386d8e435a6b1e2e4d686cd33c71b186b4d8d69ad0d99b3621ab66c359ac35a9ab50366c6d68e1cd8e46cd8d6c9d0d9b1d21ad6369b360d9b1cacd86cd9b035b1b366c1acd9b0db0366b61b33668d5b306cd68d5b26d402
  decide +kernel

theorem part_lrrrlllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd8d69ad0d99ad35a0d9b1ad361ab698366c6cd86b35a1ad9b0d6b039b466d89b346b4d5b342da6b584db16e21cd8e4e718e72730d6b1acd9b06cd386b4d9b3431cda3670db472078b935a39b45b689cb90f1726b46d368b66d13c5c81acd8d69b0d66a6cce54366c6b4d86b4d6680da6d86ccd9b0db341b36c35b361c1b36c35b31b50d9b46b64e81b3639c6c366c6ce70d9ce035a6c6d98e2da7135686cd8d5a6b035a6cd86cd8dc6e1b8dc06cd8e65ca6b0d66cd80d69b336686cd366c3666cd06b4d66cd0d99b346ad9802
  decide +kernel

theorem part_lrrrlllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllllrll part_lrrrlllllllrlr

theorem part_lrrrlllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b636c366c6cd60da6d1b636c0d9b1acd686cd8d69ad06cd8d9b0d6cd80db1ad86cd6366b41b4db0d6c6b606b35a35a74b435a6b478b4e6d16d88366b46cd61ad35a35a72d00d9b1acd686b46b4d686d8db18db1c86b35a35a72d0da5b74782366b46cd686b690e6d86d399cc1b4d6c3741ba366cd8371c02
  decide +kernel

theorem part_lrrrlllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrrlllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a72d0d96cd88d66b1ad35a1ada4366da1ad366c36b06cdb0dad1c0ec5c9b36c2e6d11e9b42ec4e9e61e33639c6c16e35b1ad821da3c39b4738335b387a6d81ad36366c35ad86b4d9b0186b4f17235a6e6d82ec4366e385d8e36c6b66c1cdb021cda2e6c4e71a7388d69e33986cd8d9b05b366c35a6cd826b66c366cd8371c35ad1b366c1c8371c6e3c1cad46d368da6d68369b46d36b40d59b3390399ce19b36c39b4369b61b4db0386cd8ce6d1cd86cda39b06e500
  decide +kernel

theorem part_lrrrlllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8e358e6c761ad0d66b46b4e5a0d6c6cd86cd6366b40d69ad1cb4e5a1ad35a3969ad06cd8d69ad0d9b1ad35a0366c6d86cd68d9b06e36366c35a6b46cd681ad3b85e23969b69b982ee1073358db1c6b4359ad1ad39681dd0bb1366d85b3688db98de305e7426d38e6731cdb0ec3a6c73602e66cd8f19b8f010d9b6173689b368d39b11b63768e0e66c763b0d9b1b3602e9d1ad8e66c135a738e61b3639c6e1b06c9b366c35a6cd820e5a6e2f11d8b93b3685d9b086e2e4e716e2366cdb05b7426b5a35b360b6c6b5a100
  decide +kernel

theorem part_lrrrlllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllllrrrrl part_lrrrlllllllrrrrr

theorem part_lrrrlllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllllrrrl part_lrrrlllllllrrrr

theorem part_lrrrlllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllllrrl part_lrrrlllllllrrr

theorem part_lrrrlllllllr : start.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllllrl part_lrrrlllllllrr

theorem part_lrrrlllllll : start.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllll part_lrrrlllllllr

theorem part_lrrrllllllrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd69b0d6cd0d66b4d86b683ac74758e8365b361d63a3b1d82e9763a11ad374c5b486ccec761e38763a3b1d80b67638d8d73046b4d8d74c5b48d9a6cb50d96c74cec62d6c46b4da5b202
  decide +kernel

theorem part_lrrrllllllrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d36366c6cd83666cd8d6835a6c6b36366c1b34d9b1ad035ad361d986ad69b0ecd03b4d85d6275b1b42ed344758ba4ecc5d886b6368d9b1b360da6c6cd8d9b0366c6cd86cd8d9b06cd8d68d82da69b36366c1acd9b1b3606b6368d8da6c6c11ad3a5a359ad0d6cd8d6c1d6c6d06d34d8d66c175b1b43b30d9b1d821ad6c6d0ed360d9b1b60bb1762762ec43666cd86d1b335a361b368d9b05ad8da36369b1b0d9b1b3608ec74763b05ae989ad8d8d66c366c7360b59b1ad86cd8d9b041d2d3a5a359ac366cd8d9b075b1b41b34d8d66c16b64bb135b17620d9b1ad1d98e8ec760ba6763a10ec5d2762e91acd61b34d8d66c366c6cd82d6c761ad8d6c11b3635a3b1d86b63b05d8e8ec6202
  decide +kernel

theorem part_lrrrllllllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllllrlll part_lrrrllllllrllr

theorem part_lrrrllllllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd9b1ad0d6d360d9a6cd8d6c1b35a6c0ecc746b69a3ac0d69d2d1ad35a1b62e4d99ad8d6c16b69b423cc5d26b5b1b42ecc41acd6366c35a762e91ad3a5a0762d3b31748d69d2d0d99b36366c1ad9b1ad81ad8da366c6cd83669b36366c05acd9b1b360b5ad8da1369a6cd8d9b05b366c6b60835a6b46b358769b0ec35b3635b0769b02eb1d1d69b0ecc106b358d6c3a5a7698ba46b4d6835b1b46b4d68d66b40d69ad1acd61ad6c6d0bb31366cd8d6c175a6c23a5d2752eb106cd8d68e969d98ba46b4e96802eb1d1ad9a3ac1ae986cd8d68d69ad1acd68369b1ad9b0366c6cd86bb18b691ad8da365a0d99b358d9b06cd6c6d06b4d8da5b3583666b404
  decide +kernel

theorem part_lrrrllllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllrll part_lrrrllllllrlr

theorem part_lrrrllllllrrll : start.l.r.r.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d68d9b1b360da6c6cd8d9b0366c6cd86ad46b4d68d683669b3635b06b35b1b41ad36366c6cd83669ad680d65b626cd2e66c46cb64d96b486cd68b66b446d2d9ac3b4761b8f05d8e8eb47608d969ad8b74c435a6b36616b366b082
  decide +kernel

theorem part_lrrrllllllrrlr : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0ec5c9ad1d2d3c5c8366c6cd86b35a366b0366c6cd86cd8d69b06cd8d9b0d9b1acd80d9b1ad86b35a366c1ad36366c6cd81b36366c3969ac6b358366c6b46cd8d9b00e6d16d89ad1acd6cc2d6b44db16e21b8dc39c2da6b586d3687368db046cd8bb45d89cb4366c5cda36c3c7086ad993596cd2356b26ad641ad6c6d0bb4d84d9ad616b5a23b4d85d626b5b1b42ed344359ad1b36366c1ad8d9a6cd81ad35b30da6b5816b6368d9b1b360da69b36366c0d99b361b36366c1acd68d9b1b36023b169da2ec46b4e9686b35b30d6b58366d1cda0b5b3635b0769b06b4d66cd0d66b5810f1c6c5ad68b5ad139721b8f0d8b69ad1b36878e11b34bc71b136696d8dc36202
  decide +kernel

theorem part_lrrrllllllrrl : start.l.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllllllrrll part_lrrrllllllrrlr

theorem part_lrrrllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cda6d0d6e0da6c6cd8d9b06ccd6c6b40ecd1d86b35b1b435b36036c6b61b36366b06d368d686cd68d66b43696f1c235b361ada41ad8d9b0d9ad1b35a0db1b46b6366c0d9b1b361af31d0b74c46cd8d6c365b202
  decide +kernel

theorem part_lrrrllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8d68d9b1b358369b1b635b0366c6cd86b4e968d66b41ad8d68d9ac6cd80d9a6cd8d9b06cd6c6d06b6368d9ac6cd83669b3635b00d9ad1acd686b4d68d69e2d06cd8d9ac366b46b35a072d39b616e23b1726b6c6b60bb4d843c71cd8e705b36c6d82dce84d9ad86b4d9b05adb0d9b360835a72d1ad3b1686b98b99b35b439b6041acd68d69ad0d69d8b91ad39d3685d88366b46cd61ad35a35a72d03cc5d2769b0bb311d2d3b3174873a35b1ad82d9b636c1366c6b61b36366c16d368d9b1b3608da69b36366c16cd6c6b609ad8da366c6cd82d99b36366c106b4d68d66b43b85d89b35b1b360b5b63684769b0bb135ad8da1769b0802
  decide +kernel

theorem part_lrrrllllllrrr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllrrrl part_lrrrllllllrrrr

theorem part_lrrrllllllrr : start.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllrrl part_lrrrllllllrrr

theorem part_lrrrllllllr : start.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrl part_lrrrllllllrr

theorem part_lrrrllllll : start.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllll part_lrrrllllllr

theorem part_lrrrlllllrll : start.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b39c2dd36c135b4ec1b86cd85b98de30f19b1cf0d8235cc5ae9d836366c2366ce1738d8e6cd8366c26ab654366c7361b36366c1ad8d6c1b3616d8ec366c6cd83b1d86b63b0366c6cd826cd8d9b0d8d6c6cd8366c2d9b1b361b1ad8ec361b36366c11ae9d834d9b0bb1d86c6c6cd846cd8d9b0d8d8d9b0b99ce1b1cd8f1b04d956ca835a56b5528da95a9b4ad94ada944b66c6cd86c6c6cd86cd8d9b0d8d6c761b0d9b1b3605b3636366c366c6cd86cd8d9b02763b0d8d8d9b0b66c6c6cd846cd8e6399cc366c6c6d833656ca46b4d68d69ad98366d82d99b1b3616cd88d69b1b16ab486ab654ad956a946ab4ad55a94d95aa24
  decide +kernel

theorem part_lrrrlllllrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
