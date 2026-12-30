module

public import PeakReview.Proofs.MixM4.Part0041

/-! Mixed root 4, leaves 824060 through 843589 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrlllrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738e5ae643b361c6cd8e839c6e1ce37036cce46ad366c5a1cd9ad2d06d6a6a6c4ecda03699b4c5ab6c63709ad69ad0d96cd88da9b11b4d68d9c35b360e6c4dac66ad68e86b67135a0754b5ab5136a66d93173336c6369ad08d9b1a6d35a35b0d6cd8366c41cccd9b1c34d9a731b3636704d6d3196ccd99b08da69cccd9c6274cb6a436cd8e361b3671a6cd8e06cd8b4d9b45a1b64d668d69973336718c0396766c1b63366399ce06e6721cb39d9b038738e70e9c7630e71ce1b8e9c06ae6635cc6d9c0e9cccda71a0eae6470d9c66cc6cd872da639731b6701b9726b90371c9ad35a346e636335d31b360736396cc366c66b8db4300
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrlllrlrllrl part_llrlrrrlrrlrlllrlrllrr

theorem part_llrlrrrlrrlrlllrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrlllrlrlll part_llrlrrrlrrlrlllrlrllr

theorem part_llrlrrrlrrlrlllrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b1c3b361b8d878dc6c0d9b2d9b0d8f19e246e36335b1c6cd8e1cb66c3606cd8d59b8d8c1adb2935a6cd8d916d8cd98d9b1b1b3608d9aadab510d9adb291b360366ab516cd89b362d9b11ad2d6935a5ad21b32d4d5a2d9b136996cc9b32d9916cda22d5a5ad26b2d3665a2d66b1135696b26ccb64d96a2d9b116cd5a6a96cd22356ca5ab6589ad962d6a903366c6c6ce1b358d8d66c16e3636c371b1b0d69b1ad3426cd56d688d9b3634366c6cd8366c6b46cd8d6c0b69d4b66b11b3686cda366c1ad35a35a6b410
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce5b5a2366cd8c366c6cd835a6b46b4d682dc752db11b8da1b8d8dc6c1ad35a35a6b413ad174d9cc26cd8bad11ad358e4e56d2d1b3621d68b9acd13673174d99b308da72d2e41b3635a6c174d99ac2d5cc9b13b45d32396c9b362d0dab45ad3589d359ac2d6a6c46b4e5d20d9c6ce08
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b5366b16c8b55a6cd8b644d566b362d916cd69688da5b49b4b690d69ad16c9ad3568b7116cd8b5a4d9ac5b36226b4d68b9c4d5a6ad16cd88b66b16b49acd68b66c446b4b5a4d696b520
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b66c4db16c8d5cc9b36368d9b1b41359ad1b51b362d5ad072d9b136c5c8369d1a6cda3986b64d6c86ba635a74731b362da6039725ad366c6c89b362d9b136c5b235cda3871ad6c6cd86d35b03c11b670d8d535ac71b368da1ad935b203999b38e1b36366c366c6cd816ce8e6366c6ce0d69ad1ad35a09ae63666c6ccd60ba666d38d1b36366c11b4d99acc2d5ccc6ce4d9a1367316d366c21b63366366c6c6cd82d9b1c6d8e1ad363671b04e99ad8e1b36366c366c6cd816ce8d366c730d69ad1ad35a08db2d45ad35a6a26d3666cc2d5ccc6cd6366840
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d39696b366c6c88d9b19b5b0d8d50d9b46cd9b183b296b59b1b246d8ce4d9b1b1b360b66c71b386b4d8d99b046e8db296b35a6a21cd9cad2d969aa4371b40
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrlrlrrrrrl part_llrlrrrlrrlrlllrlrlrrrrrr

theorem part_llrlrrrlrrlrlllrlrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrlrlrrrrl part_llrlrrrlrrlrlllrlrlrrrrr

theorem part_llrlrrrlrrlrlllrlrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrlrlrrrl part_llrlrrrlrrlrlllrlrlrrrr

theorem part_llrlrrrlrrlrlllrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrlllrlrlrrl part_llrlrrrlrrlrlllrlrlrrr

theorem part_llrlrrrlrrlrlllrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrlllrlrlrl part_llrlrrrlrrlrlllrlrlrr

theorem part_llrlrrrlrrlrlllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrlllrlrll part_llrlrrrlrrlrlllrlrlr

theorem part_llrlrrrlrrlrlllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72cdc672738dc39c7033e2c4d9b1b1b36196cd8d8d9b0a6cd68d9b0d9b1b360e2d9ab46cd86cd8d9b051b2ab65a94d9b1b1b36196cd8d9b0d9b1b0a1b3634b66c6d863669a5b3636c22d9b2d92b66c6c940e5771b06e3ac70f43718ecd8766c1d9b0ec06dc6721cb3ac771b031b66c362d9355b361b16cd88b66c6d16b26cd8d9b0db360b9b46d844d9a5b3626ad9b116d8d8b66920
  decide +kernel

theorem part_llrlrrrlrrlrlllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrlllrlrl part_llrlrrrlrrlrlllrlrr

theorem part_llrlrrrlrrlrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrlllrll part_llrlrrrlrrlrlllrlr

theorem part_llrlrrrlrrlrlllrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b358d9b19d30d9ac6cd5ac60cd9b1b361b4d8d9b04d66b46ce1acd68da59b415b34d98d9ac6cd608d9b1cc6cd6a636705b36366366c6cd827334e59d1a2b6669b358e610e69ac6cd66b186d35a366c1c9ae4da366c369ad91b360c6b35a35a59cd0d66b46b35a5a0ad9ac6cd61b9358d9ac186cd6a63a670d9b1b3982d9b1b361b36366c1369674731ace5a367056cd6366366b1b3820
  decide +kernel

theorem part_llrlrrrlrrlrlllrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ad6366c4dab583b518d69ad1a6b58d9b11cd66b0ed02b66c5a6b5346d34ed41ad366c5a356b1a74d6c414dad465a9b535b13d0bd1917534f23c635b169d346d693828f4656a9d68cad51b4e34d69a7691e30a6ad99355a3567a4cb510d66c69ab58d9b11b4d9b0eb41b359b1a35a674d9b01b16b4d9b168d6c69b4d690d9ad1b35b1a0e26b5366c4dad43d18d6c5a6b5366c47356b0f40cb66c5a6d4d1d35b13d06b4d6c5a356b1a735a414735b0f0d3666d6870ad699b91e8c6cd698d9e814f1969d32d45da4cd369a7a4730a0
  decide +kernel

theorem part_llrlrrrlrrlrlllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrlllrrlll part_llrlrrrlrrlrlllrrllr

theorem part_llrlrrrlrrlrlllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x738d9b1c39b34d6c0f1ce1d4364e71d8e1acd68d8738e70d86b2359b19ab58d9b11b4d9b0dad06cd66c68d699b4d9b01c5b8d69ad18d9b19ad30e71ae1b366c60d0dad1699ad3638d92735b0f434d99cd6c1c2b5b19d31da31b35b18dba043c56c9ce2e4d646e366c6366cd366c0d9cc6c362e71b86cd9b18738dc3706b21cd8dad19d495ad3638d930399cc6cd874d8e1b36366c3b46cd81b36335b18da6cd87683c66cd8c6cce6cd80da6c6cd86cda366c06cd8b366c5a1b36363662d9b1b1b361366c6d3386cd8d9d305b36366c366c6cd821cae9b1d30dc6cd8c6d686e31b36366c366c6d80d9a5a6b4d68b643b166cce4d9b1b381ab5a580
  decide +kernel

theorem part_llrlrrrlrrlrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrlllrrll part_llrlrrrlrrlrlllrrlr

theorem part_llrlrrrlrrlrlllrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b64da68e5cc366c71acd68e0ea6d1b62d69a1d6c38d69b1c0d9b3361b6a1ad1ada4dc86cd99a72da60d5ac369cb69035a6b469ab58d9b11ad4d69ad0db506cd8b9935c9ad1a359ad1a6d35a6b406b9358d9ac36a66ad989aba46ce4d60369cb45c9b36a2d0
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cccd9c639b44d9c69b3636868d72716ad99a30e6c9aba4d1b62e983966cb4d689b638d98d91b4cd6c6369ad0b671a6cd8d98721b5535b2367345aba6390399a6ce386d6361b93669acd81ab51b4d669ba0dad60d5a86cce4d9b0e99b631b34d98db360365b24db3361cd99b38c1b2b6503996d4a6b4d68d46ba635a3535b4b1ad35a06b998dc2d66ccd1939c5b528d9b16d4c9ada8d6b623506b662d6b44e572396d26b43573346b3636b0735b341ab51ad62d5acd1395b52036a6b919b35ac8c4
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrlllrrrllll part_llrlrrrlrrlrlllrrrlllr

theorem part_llrlrrrlrrlrlllrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7336a4d7239a6b4d68c35ccc69cccd9c689d2b6a4734da9396836a6d86e172d93686ad99a369b0e6d60d8e9acda1e86c0d9b169b6346d4d3706b94d9b168d6a6b469b536c41b4d6366b0e9726ad1b93580db166e2c366b4d68c6cd8cea6b606d39358d9b1c6b35a306b936366c39ad87869ae4d81b534dc3c635a6b469b536c475356b43c0d9ac6cd1b4d6366b01b8b3650
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrlllrrrlll part_llrlrrrlrrlrlllrrrllr

theorem part_llrlrrrlrrlrlllrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d68b69b351366c5da235a6b1c9cb35a366c43a96d5a275a2e9b39846d35a6b1c83671b30b66ccd616ae6636475a2da646b68d69ad1a1b58b5a6b239acd616ae64d88db1ad90738d9c1366c5c9acd72366c46ab5a366c4e6ad681da2e6c4d9b172366c5a6ad6366c41b6172e5366c5a366c5a6ad63439b16b53272d46b4d9b1683688
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d4d9a6b360b574cc6cd635a6b41366c5d3708d9b1735b09b4b4d6d2366c43574cc6cd8d9b0d9b1b3605d334d69d1cc35a6b46b4d68274d99ad382d5ccc6cd635a6b411cd5b30b6a6b4d8d69ac1366c5b5b0835a6b46b4d682d5d331cdb05cb369c68c9ce2da991cdb0b6a64d9b16a1d334d69d1cc35a6b46b4d682d69d1d31ad35a369d07384d74c6d35a173335a7468e236a6cd8d9b05aba668d89b6c2da9906d8d9ad04
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce34d9b1cc35a6b61ad366c0b66d1cc6cd8d9b0736b41396d631b2d9365b305d334d69b4730dc235749ad358d99a17333671c36c6d09d359ac2d7331b84366c71b386cd8d8d66c16cd8db0d9b1b0d69ac6b4d826b638d9b1b43671b361b38d9b02d9b46cc6cd8d9c1b35a35a6b411b3669a8b66726b4d6135d26ccd8d99a17333671c366c6cd0835a6b46b4d682
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7333671c366c6cd86cd8d9b02d9d1a6cd8e61b36366c366c6cd8135c9b3636366c6b417333699a35a6b61ad366c08e9cccd6985ab9935a6b61ad8d826ce62e9b3359a10db19b31b3636366c16cd8e36c70d9b1b1acd8d8274cdb1c366c6cd86cd8d9b02d9c69b368e61b36366c366c6cd811b65b22d69b363644e9b335a616ae64d6c6ce1b36366c08366c6cd86cd8d9b02
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrrlrlrrl part_llrlrrrlrrlrlllrrrlrlrrr

theorem part_llrlrrrlrrlrlllrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrlllrrrlrlrl part_llrlrrrlrrlrlllrrrlrlrr

theorem part_llrlrrrlrrlrlllrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrlllrrrlrll part_llrlrrrlrrlrlllrrrlrlr

theorem part_llrlrrrlrrlrlllrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b362e4d69ad1a3566b46cd89d359ad03b173626cd8b91ad35a34d5ad1b3620da2e5b1ad1b362e356b4687362da9a39728d71b362d071359ad1a735b11b56b0e1b362d356b46cd88d5ac6cd89b5a8196b4db168d6b1a6da435a6cd8b46cd8b4da9a0c8
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b5359a6b4e60b5ccc736b41367317388d9b1736c26ba4d6d88d9b10d5d331b36366c366c6cd8174cd35a74730d69ad1ad35a09b4d666b8d82d5d331ad68d69ad047359b30b5a9ad3635a6b04d9b1735cc20d69ac6b4d682da9c5aba668c6cba946d8ba6366c5a1cccd69d1a36c6d682da71a6b4da3698723731ba16ada668c8da9b639b05ab998e47370ba641b6c1366c5b26cd8b46b535cc8d36a6cd887356cc2da9b1366c5b2366c5e274b4d72366c41b616b535a366c5a6ad68d0ea65b9629ae51cb94d9b168388
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrrlrrl part_llrlrrrlrrlrlllrrrlrrr

theorem part_llrlrrrlrrlrlllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrlllrrrlrl part_llrlrrrlrrlrlllrrrlrr

theorem part_llrlrrrlrrlrlllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrlllrrrll part_llrlrrrlrrlrlllrrrlr

theorem part_llrlrrrlrrlrlllrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b68d6b42d369ad1ad5a85a2d6a6b51ad35a15b29ab5356ac356b1ab560ad9436b46d685a6d2d5a8e56b50b516b4d68d69a2b535a9ad61ad4d685738a0
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x738ecd86d0ecd871d9b0ec0e71ce1d638ecd8703a9ad46d6a1b5ac3ad80dcd86b4d1b363986d9c36363699ad8e86cd81d9b0da39b4da1ab4d0e673a1c6d6c36cd83701ab698b669acc4da5ad688e5ab49ae90d9b339366cc1ab94734e66ad2035d1b3364ec1b5a1abb0c6cd8d9b0e6731cd81ab998dcc6c39ab6836b91c3666cc6cd872db18dcc6c1b9726e40da6c6cd8cd69873368d9b36300ecd8739c1d9b0dc1db361b66c0738eaa6e43b361c7339c3839c738738ecd8703ac6b36586d6ac1b66ad0ecd807a2bad86c7638357661b63366367306e6721caecd831cce6399cc39c7386ce600
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrlllrrrrll part_llrlrrrlrrlrlllrrrrlr

theorem part_llrlrrrlrrlrlllrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x738dc3766839c70ecd8738e70766c371ce0366c66cb66c363b291b339366c366c746d8e1b66c3606cd9b18e56cce46d9b01cdaa8d6cb645b339365a6b4439c6b6ad4839c6db2a1ce3700d9b16cd89b362d9b116d2da4da5b489acd62d64d5a9ab516cd88b55a9ab4d62d9b11355a6ad3562d9a45b35a5ac88b56a5ad49ad4b5a4439ce1b8738c6cd8d8d9b1b09ce39c39c39c7835a6c6b4d11b8d752371b3630dc6c6e360d69ad1ad35a0b9c72d6b21ce370738dc39c6e06b4da35a6b420
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x738db54399b1c6db0d8eb6039c6e1d38d9b1c0d69ad1ad35a139c754da1ce3ad870738e70e71ce06d36369b08dad16d366a46cd8b6d11ad358e8e966b46b4d681d4b6ad236b45b4d9a88dc6b4d63906e3985cd9ac4d749c8db85cd0eb46d1ad35a3a0dab26b3646cd66a2d5ccc6c8738d6d039b1ce10
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad2cd9b168b59b34b44d9b34b45b35622da6b91366c5a6cd8b45b362e4d9b17226cd8b9366c5c8b66c5b26cd8b6445ae4d6b488
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d9b0e3966c6b66c6c90e71ce1d9b06cd8d9b0db60e71ce039c6e1d638d9b1d9b00eaa6d91acd96c6b6136c66c9cda21ce36aa6b641b66ab5a439c7380e5ad35a1cb46b9366c66cd8d826b4d68d5ad0d9b16b4d683969d8b906cda398d9b46ce0d6cd686b43a66d631ad368e98d9b16b4e8072ad6cb644f16b4d6878b646ae9366c6d1b363608d9b1b361b66c1acd86b5a3a366d1ad835b4da1ad01ab998d69ad1ad3661399a6cd8e86e2369acd6a16ae66390e6cb4d5686b4d91ad3968e720d66cd8d8d9b09b63366369b2d11d336c6365b31b3360b6669b36398736d086d9535b4d48d9acd616ae93a6d100
  decide +kernel

theorem part_llrlrrrlrrlrlllrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrrrrrrl part_llrlrrrlrrlrlllrrrrrrrr

theorem part_llrlrrrlrrlrlllrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrrrrrl part_llrlrrrlrrlrlllrrrrrrr

theorem part_llrlrrrlrrlrlllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrrrrl part_llrlrrrlrrlrlllrrrrrr

theorem part_llrlrrrlrrlrlllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrrrl part_llrlrrrlrrlrlllrrrrr

theorem part_llrlrrrlrrlrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrrl part_llrlrrrlrrlrlllrrrr

theorem part_llrlrrrlrrlrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrlllrrl part_llrlrrrlrrlrlllrrr

theorem part_llrlrrrlrrlrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrlllrl part_llrlrrrlrrlrlllrr

theorem part_llrlrrrlrrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrllll part_llrlrrrlrrlrlllr

theorem part_llrlrrrlrrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad4d68d5ab1ab50
  decide +kernel

theorem part_llrlrrrlrrlrllrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b368d9b0d9b1b360d8b66b46cd86cd8d9b071366c5a6cd8b46ad3696cd886b4d9b168d9b2d065ad35a35a6b62d0d69ad1b4d696832366c6d86d8e15b3636c366c6c29b4d6b48d98d9ad1b360ad69ad2d1b3a1b35a366c14366c6c6cc6b45b36363670d689b35a366c366c6cd835b0b66b46cd86cd8d9b06d11caad965366c6d86d8d856cd8d9b0d9b1b0a0
  decide +kernel

theorem part_llrlrrrlrrlrllrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd9c6359ad366c0d9c6b0d68b66d1b35b186cd8db06c4d996cd89b369b116ad8d66c369aad609d53b388cd9ad69116cd8b4e99b16cd88d6c6b49cd690d5a6cd8b66c46cd6c6b483623671b1726b2c5b35a638d98a74cf42d749b0d699cc5b6622da73645b5a389b368b67110e669ac5b38d935689ce39c366399c2d9b546cd9b186cd8db06cd846b5359b1789cb45b35a638d9c320
  decide +kernel

theorem part_llrlrrrlrrlrllrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrllrrllll part_llrlrrrlrrlrllrrlllr

theorem part_llrlrrrlrrlrllrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d365a6b16ce393588d9ad0d9b46cd8396c9b636366362d9b1b1b386c46ce556cb287569ad0b66c0
  decide +kernel

theorem part_llrlrrrlrrlrllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrllrrlll part_llrlrrrlrrlrllrrllr

theorem part_llrlrrrlrrlrllrrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360f2ad9516730d6b589b34b66cce11b4d69b1ccd21b35a366d072d366c722d9c6cc6b4d68d8d69b04e9c74c736366c39b605b36398d9b1b38366c6cd86cd8d9b023b296b65b226b4d9b1c6ce0b999b631b3636366c6c10d9b3371c1cce4da6c726d368e6d016cf296b65b22039c5b3626cb9c46b4b693696b4874e8b5b26ad91365ce88d6a5ad26b62d6a40b66c6cd86cd8d86cd8d6c39b1b3606cd8d9b0db360d69ad1ad35a072daa4e6ce16b4d99b08d9aae4366b6b11b360d6a6b46e35a0ea5ad5a26b4d66b0b95b631b335846d396c86d9a72356b350b66d06d3635a6c04
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ae936ad16b4d5a2366ab4366b6a46cd8369b1ad360e5b49b3568b99731ad11b35a86cea5ad62366c1cce60e6b45b53626cd8b646cd8b4d9b1686b4d99a2d5ccc6cd139b3616d4d688e5b26cd8b41cce706d4d8b57331b1365b4c8d729ad0d5c9b35173336718d9a26d35a2d5ccc6c472d9939728367302
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd962d5a9366c5ad6235a6b43659b2c5cb36589b35a2d966cb11cb9365a0
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrllrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74cd3674730d9b1b361b36366c0b5a74731b4d68d9c1b36366c366c6cd8135b531b36366c35a6b46cd8174ccd69d1a366c6cd86b4d68d9b0235a9ad8d6366b1ad05ab99a35a6b46b535a09ce66cc2da9b36369b04366c731b3636c1b36366c369b1b3605b363670d9b1b360d69b1b361ad35a369b026d4cd6b474366c6cd86b4d68d9b02d69d1cc6d35a36706cd8d9b0d69ad1b36046ae6366c6c6cd8d82d9c66cd8c6cd8d9b0d9b1b04d726cd8d6369b1b3816ae6635a6b46b58d6820
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrllrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b63a3b1d82d5ccc6cd8d9b0d69ad1b3604e6b61cdb05b718e8d6d713c87608d9b1b361cd85d8cecc709ad8b6a35b16b6236cd87310d6cc5ccd36639c6cd86cec09b362d5ac738d9c3673811ce34b66cd8cd984ec6d86e174cf31c20
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrllrrlrllrrrrll part_llrlrrrlrrlrllrrlrllrrrrlr
