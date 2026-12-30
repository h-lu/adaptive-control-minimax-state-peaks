module

public import PeakReview.Proofs.MixM4.Part0035

/-! Mixed root 4, leaves 706716 through 726376 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd3599ac2d9ab44dac5c8d66b3616d6272d0d996b4d1b38b66c45acb64d9a5b3489b34d96cc2d66cb511ad34d6635a6b472d3582d66c6b4d35984d69acd616d6882d9c9b173349acd96a36c4d9a2d6ad1b58731135a7316d2d3586d68b93968b69726d8c46cd358d69b1acd8235b3456d29ad8b51b3562e536c5a86acd8e5a6b1ad30b5a6b2d6135acd16d622d9a6b4cd15acd668a6cd58b941cb4d8b59b136b1b46c56d8b935a21cb4d3598d9b16a72d1b62e4d683596c9b34b6640
  decide +kernel

theorem part_llrlrrrllrrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrrllrl part_llrlrrrllrrrllrr

theorem part_llrlrrrllrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrllrrrlll part_llrlrrrllrrrllr

theorem part_llrlrrrllrrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b69936a35b363689ba6436a6d1b53a0b99cc6cd856d36366c36a6c6d360a6cd8d9b0ad9c6cd86ce367051ce2d69b43997388b66c5b3626d362d9b1139974c6cb9916cd8b698d9b16cd8886cd8d68b671b361b2d9c13699cce6367308d8d9cc6cd856d36366c369b1b4d829b2d9356c8b671b361ce3670504e9c6d4f21cce705ad4da2e66c6ce614d96acd96a23569ab516ad3996a26cb6a4355b36366c29ab5b1b451b538b997326cb991356ad365a8822
  decide +kernel

theorem part_llrlrrrllrrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b669368db26d0d6ca6d46d93682d9b1b3616ccd9c365b309b36366c6cd846c6cb64d96c8b6716cd89b38b6711356c6b516cb99365cc886cd8d9a2d9731b2d44d9b36366c2363669ad17339c357309b366c6cd846c13671ce1b38e616cad69ad14d6ca365b2d9365b226b5a6d10d5b3629ad51ab5a6d14d6ca08d8
  decide +kernel

theorem part_llrlrrrllrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrrlrll part_llrlrrrllrrrlrlr

theorem part_llrlrrrllrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d38b9974c6cb991356ad356a23669ad85b34e99b09b2da90d5b2d9356c89ad6a711d32e65d31b2e644d5ab4d5b082d9b16cc9b362d9b116cd358d9b1b3429ab4e65a8b566b2d446ad3665a8b65a9b32d9136b16d5886ce366c39c6ce0ad9b1b361b94d8d9b05399cc6ce615b34d6366c6cd0a366c5b326cd8b66c45b362d99366c5b36226ad3996a2d969b32d9104d6c9b45ad8d39c26d9368b5b89b446d4b6935a35a6c359b3456b359a29b4ba51b58b6ac4d6822
  decide +kernel

theorem part_llrlrrrllrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab65b26ad44d6cc8d5b36366c26b5a6c435acd8a6d51ad5b1ad136c82e66cc7339856cd8d9a366c6cd829b36366c2b66c6ce6146ce2d9b136716ce22d9a5b326cd8b66c44e65b1b2e645ab53596b221b36366c2d9c6d361b2da6c1356c6ad46cd8d9b08d8e67387339856d36366c36a6c6d360a6cd8d9b0ad99b34733670504da71b537306d38da705ad4d6a2dad14d97235ab516d6272d0e656cd8d9b0a6adc51ad4da2d9a6cd85365b568822
  decide +kernel

theorem part_llrlrrrllrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrlrrl part_llrlrrrllrrrlrrr

theorem part_llrlrrrllrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrlrl part_llrlrrrllrrrlrr

theorem part_llrlrrrllrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrrll part_llrlrrrllrrrlr

theorem part_llrlrrrllrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1aad53956a8e55cac6d9b0ad36cd15a0
  decide +kernel

theorem part_llrlrrrllrrrrlrllllll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b532d5b3345366c5ca366c5d4a6b370b43a666b4e8e46c5ad38e4d69ad1ad38326e4cb56d33451b532d5b4cd14d9b174a0e6b60dad15b4a72b51cae535a86b34d69b1b4c2d9a6b2d6135b16d622d5b4cd15acd66c29d2b6506366c5a9b2d1b62d39a1cada94d9b16a366c5a9b62db1071ab4d635a68d9726b16ad4d6822
  decide +kernel

theorem part_llrlrrrllrrrrlrlllllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ab699a32d9a6b4ce614dac6c5b528db346ac5b58a6acd9a5ad2366c435a71cc6b62d35a39b62741cdad05ad368da635a6b46b4da0c9ada98e2d9a6b4ce98646adb499a39b60b699a6b4da369864db361ad9b05ae998c835b346d6873865b5a2db139689b3358d69ac6b4d0d6a6ab590d6b1b56835a2d66c6b4d635a616cd3596b09ad62dac44359b2d46d89b346d4db0d86d6358b6b14d66ad46d88d65a6cd2d991b3626d36b01ab535a35a6b0db1726b45cae539680da6b5a466cd6c8c2
  decide +kernel

theorem part_llrlrrrllrrrrlrlllll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrrrllrrrrlrllllll part_llrlrrrllrrrrlrlllllr

theorem part_llrlrrrllrrrrlrllllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad8b53968dad1a73436a56d68a6cd8b946cd8b94d6b46d20d66c5ad358738d2b969ac4359b1cb93639a61acd8d69a6b303716e22d69cb46d8b4e6872ba94d9b168d9b16a6d8b419ad3635a68e56a6b46ad4d6826b3358d969ac72d342d9a6b335844
  decide +kernel

theorem part_llrlrrrllrrrrlrllll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrrrllrrrrlrlllll part_llrlrrrllrrrrlrllllr

theorem part_llrlrrrllrrrrlrlllrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce36636ce0b66ce139672e46e636ce08d59b32d46e636ce09cd5732d40d9b16ad9a366b1b3609ccd8b674c4738e639c7382d9d31356b1b38e636ce08359a9acd61ab4d5a3966b02d9ac5ae58c9ad8da36b60b51b38e636ce0b64d5d2d1b4d886ae99a366c6b35a0ba669ad3a3a61b84d9b16b5323674c5b53626b638dad0b66c41ad35a356a6b41356cd16cd89cd5ccc469b53566b50f0c6b4d68b66c4d9ccd37308d5a8d56cb51b93626d72c46b416d3730b4da9ad88daa6cd89e90d9b174a6d33742d9b11ccd3730b66c4da9b3620db08
  decide +kernel

theorem part_llrlrrrllrrrrlrlllrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b362d69ad1b63b04d9b16cd88e6731cce616d38d6c6d826b35a3671b386d9c10d96b35a3926cd8b6646e6362d66b46cd8ec1366c5b3620d9b1acd61b366c0ba669d38e986d8d9b05ad38e4d69ad1ad38389b35a2d5b4cd191acd69b0b56d33471366c6b61b66c175321d33a63a674c366c6d82d69ad1cb4dc86b935a35a6b41b58d9b04d9b1b385b4e398d69d1b4e0dc23a6674ce46cd68d9ac16b4e8e98d69ad1ad38369b3609b33670b56d3346c41ad35a35a6cd04d66c5b3626d9b1b611b363731b6704daad9681b38b535b362365b3626d9a6d841b35a366c16cd8b6a53666da16a3671cc6d9c16a6ae5a366c435b1a5d334e9c74c326cd8b6a51b362dac64db1c6e85b3620da6cd608
  decide +kernel

theorem part_llrlrrrllrrrrlrlllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrlllrll part_llrlrrrllrrrrlrlllrlr

theorem part_llrlrrrllrrrrlrlllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b38d9c36ce0b993a5a74ba46d98d88e65a6ce2e51b6636274d59b32d40d9b16ae668dc274e8dd0b66c46ce36636ce0b66b139672d1b98db3820d69ad1ad35a0b95d4a6cd8b46d8d8b5356b46d886ba668cb966b4e3914d9b16d4a366c5b529ad3a36b60b506e84d673345b362736c45b54d69ad0f426cd8db0b66c4d9b4d88cd5b345b3627356cc4616d8b4e5a3a5c9b4366c5ca6b62d1b4db0b4da9c8323966ce345b36274d5b4466d535a6b43d431b38e636ce0b66c4d5d2d1b4d88d68d59b32d46cd89cd5ccc46c16d362d35ac6d88d6ac6cd89b6a0d9b17529b36d0b46d3730b4da9b4d883709b5ac32da6c36a9b3627916daa322e5c9c74c6cd8b4e5c8e9b6274190
  decide +kernel

theorem part_llrlrrrllrrrrlrlllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrlllrl part_llrlrrrllrrrrlrlllrr

theorem part_llrlrrrllrrrrlrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrllrrrrlrllll part_llrlrrrllrrrrlrlllr

theorem part_llrlrrrllrrrrlrllrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad356a356a6ab542d35a6ad46ad4d5a85a355aa6e2ce586ad3568dc569b8ad05b26ad4e59a8d59ab1b2b4e5682e4356a6acd586ad4b95a6cad05b26ad4d59ab0d5a96cad395a0b91b2b4dc568d9b15a6d35a2b50e715a7362b46cd8ad4d69ad15a83366d684d95a72b47362b536c5687362b4db15a36c6d856a6d35a2b506736b420
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d68da635a6b46b4da0d56cd89cccb66c4396b58e1ad38da6366c5ad3680d5d3346b4da3a635a6b46b4e81cd5d3340dc6c5ad35a1da369b0dc2d726b41b6a335a35ad0e9b27a1cb64768cd96c826b35a36a35a6b46ad68366c5b3627335a2d9b106b4e8e98d69ad1b4e0d9b16b4d686b58b66c435b531ad3a3a635a6b46d3a00d5b4cd196cd359a6c29b358b6b146d9a3562d6cc53566cd2d5a86cd88734e8e635a7346d3839c2d69ac6d31ad35a369b419399ad638716b34d69a6cc32356d33473616d334da6d1cc326d9b0d62d5ccc640
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce68d9c366c6d839b82d9b46cd86cd8d9b068d6b1c6b35a35ac1b16b4d36635a6b46d360c8d999b631cd85b36398d9b1b60d1ada6362e669b4e39864359b363637074b9366d1b386cd8d9b01ad2d94d95a8b9c4da56d29b4ad991738872cd5a8b66726c8db19ad8e1ad939685b36398d9b1b60e20
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b5a38d9b19b3630db30dad3a1b36366c366e06d69b02d99ba1e46cd98dcc1ad35a35a6cc1366c5ad35a1ba4d9b1b46c2d9cc478cce69e1cc366b46b4d68235a6b46d35a1b2d9b41d364e3c7362709acd68da8d69ad1ad68366c5ad35a1ad68b66c40d6cb645b3393659b1acd826d6c70d9b1b361b37039b60dad3686cd8d9b0d66cd81b5a6c0b699b6878c6cda636cc1ab4d9b0d5ac6cd811e2cd8db2935a6b46cd686cb66d06e4d6c638e9b3631c20
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrllrl part_llrlrrrllrrrrlrllrlrrllrr

theorem part_llrlrrrllrrrrlrllrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrllrlrrlll part_llrlrrrllrrrrlrllrlrrllr

theorem part_llrlrrrllrrrrlrllrlrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x734ce636c5a734734e0d666b1aad69b035cc6b359b03716c8b5a6731ad35a369c196b3635a69acd0a6b698ad9b3450d9b16a6d6346d4d3706b65366c5a8d5a6d4db106ccad69ad0dc715ad3621ad38dac66b86d983599ac6b4d68d69b01b368cd9b5185ad3a68e69e0d6a6b62d1ad39a0e6d835a6b46b4d61ab535a35a6b418d6b1d1ad8b8d68d6b071accd635a6b1ad34308
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6acd996a366c4e9ab35a839ab5a1e0d9b174d6c274ce5c366c46b35a366c4e6ab99680d9672c72cd686e2ce6d1635ad169b4b40e70d6a6ab5a346ad68d39ad607362da99366c5ca36696c9ab9968d06b4d68d69ad41396ad68e1b26e93646ad68cd9b16b5839c6e18e96b63873639b0d05b4b4dc8db518d9b16a6d6346d58d36d40e9b5a08e9ad8786cd8cd9b186e8cd9b19b6306ad6366c4e6b58366c71b36360e6ada1e1b3636366c6e016d634db50db518d69726b58d1b4d6936d40d69ad1ad3568273358b5a6b435b531cd8db0d85b3662372669b534dd0f461d6366b410
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6dac334d6ac6cd89b6b06dac30d69ad1ad35a0b6969b46e4c6b4e968da9a6ea06e135b361ba4d366c17334e5a7474c32366c5ad35a1b6a3365c8b9a6c479334e9a791e30dd826b35a35ac35a6b46b35a0d6cd872b510
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrlrlrl part_llrlrrrllrrrrlrllrlrrlrlrr

theorem part_llrlrrrllrrrrlrllrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrlrrlrll part_llrlrrrllrrrrlrllrlrrlrlr

theorem part_llrlrrrllrrrrlrllrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd6c68d99b6c0d9b1b3660d5b35a1ad0e5b31d1ad8e35b0d6d8c1ad3635a68d69ad1ad35a039726ce6366c366c6cd81e4d669b34d8d980d9b1b61cd871b5b0da399b5b0366c6cd8356cd686b41ad9b1b1b839726cd9a366c366c6cd8036c6d6859b64d5b48b45ad4d6a35a9ad42b535a5ad31ad335a7057286d68d8b4d5ad26ad945a2d6a6cd86d9b066c9ad335a6d0da65b4da0cd910
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8db668366c70d69aab51ad35a1ad35a35a6b40d9b1b361cd9b06b358d66b0d66b1acd60366c74cd7072d9b11cb6638dab5a06d9b0dc8d9a72d986c1cd8ad69ad914d6a35a95b35629ab50d95b64d8a6b51ad999b314d7281ad93669732369acd634366b646cda0d69acd586b5359ab00d635b1c726b4b66c4d72365b235a6b41b4da1b3636366c70d66b1b62c6b358d60c72d8e36ad60dad8c366c73361b1b669ad80db1726b472cd61b362d6c4d68e5c9b2e40e70da6b58d1ad336b606cda366b4c1ad359ac356a72cd96060
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d359ac72356c67356b0366e46ce66c60e59b2c7370b35b161acd58db26c5a6d362d039c35a6b51b35b1a1b35a366c1ad35a35a6b41356b471ad5ad06b56b186cd8b56d2c39b16cd88d6b1c6cd8b56b01ad3359b0d726c6cb936066b535b168d6b1a6d6b0365b529ad46b4b4d6b1a0dad1b4d682356c6735ac1b68e1b35b18dad3681cb358d69b0e6c59b4b1ad35a066cd6c68da66da0d9b1b369835a6b46b4d5a8272d6c70dc6e18dc9b8d8c35ac66b4b6b06cd8d9b0d872d6c6366c6cd86c0b6a69ba46e8c6d2d36a68da69ba0735a35a6b410
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrlrrrl part_llrlrrrllrrrrlrllrlrrlrrrr

theorem part_llrlrrrllrrrrlrllrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrlrrl part_llrlrrrllrrrrlrllrlrrlrrr

theorem part_llrlrrrllrrrrlrllrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrlrl part_llrlrrrllrrrrlrllrlrrlrr

theorem part_llrlrrrllrrrrlrllrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrlrrll part_llrlrrrllrrrrlrllrlrrlr

theorem part_llrlrrrllrrrrlrllrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad368da635a6b46b4da0d6cd89aad4396b58e1ad34d98d9b16b4d80d5b4cd1ad368e98d69ad1ad3a07356d3340d9b16b4d6878cdb1722d9b11ccce69c6c36c6d6826b35a35ac35a6b46b4d68356cd89aad41ad368da635a6b46b4e8356b4d686b2d9b10e5b58e1ad368e98d69ad1ad3a00d5ccd15acd9b09d2b6c51b358b6b1359ad47286ce34d66d1b30cb599b1ad358d9a18d6d4c65b34d66c28d5ccd1c5b3366730c6cd62d6cc5039ab59a1c726ada668d69a6d31b362d69b40e6ad9a0e6ada668706b5a8d4e68dac6c6c366ac5b58a6cd68e51b2d8d6b30e536c6d00
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b32d98d9b16b4d8366ac4d6b31b35a8356d3346ad35ac8736b0356cd878cb516ccd69c74c326b358d6a366c5acd68366ac46b4da3698d9b16b4da0d9ab44d6b58e1b2d8d9a5ac80db15ca6ad472b94e5a1b34d666b0ad66b3614db15b28d5acd15b5a29d2b940
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd8d69b1b30d66c6ab5835b1b5a0d5a8d669acd8d9856cd359ac26b58adad1435a734734e1ad4d68da7341aad69a3595ca1b3399ac6d0d66c6b4d36607362e6c49b4e34da6d1b68c35a69b31ad35a35a6b035d31b34d66b0366c59cd8b40
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6da8cd36a69b6a1ba30e9b5a0b969b1d31ad3968e9a741935b361e4b45b335a6730c8d56cd89e3362d6c474cce69d1cc389acd68d6b0d9b16b35a0d9ab10d5ad1a735ac1b5ac386cd8b64d5ad1a35ac6b49b5ac06b4d68d6a6b35819ad36968da9a6da435ca6b46d2d36a6839b6826b6a6336b19ada86da9835b26cb642e969b46e4c6b4e968da69b90711b6a334da6b49b6a1ba30d69ad86b4d9b02da69b91e31ad369a39a781e36b41365b3626e9364b66c474cce69d1cc3620
  decide +kernel

theorem part_llrlrrrllrrrrlrllrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrrrrl part_llrlrrrllrrrrlrllrlrrrrrr

theorem part_llrlrrrllrrrrlrllrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrrrl part_llrlrrrllrrrrlrllrlrrrrr

theorem part_llrlrrrllrrrrlrllrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrrl part_llrlrrrllrrrrlrllrlrrrr

theorem part_llrlrrrllrrrrlrllrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrrl part_llrlrrrllrrrrlrllrlrrr

theorem part_llrlrrrllrrrrlrllrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrlrl part_llrlrrrllrrrrlrllrlrr

theorem part_llrlrrrllrrrrlrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrll part_llrlrrrllrrrrlrllrlr

theorem part_llrlrrrllrrrrlrllrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrllrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e4cd3969d1cc35a6cd86cd8d9b02e5a7474c6b4d68d69d06b35a35a6b41369c73536172cda668e6c23699ae58e85aba668d6c6cd6826cd8d6c36cd82d9ab10e969ba47931ad3968d69d06cd8d9b0d66c6cd816b4e968e5a790d789ad1ad35a0d69b361b358d66c09d4cd5ad1d0d9a6cd86cd8d9b02d69d1cc6b4d68da706b4d68d69ad046b3699a366c6cd86cd8d9b02da71a6b4da3a61ad35a35a6b41399b96385aba668d9b1acd6820d66c6b3586acd63566ac0
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrllrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ae6366c36731ae60ba666b4e8e46cd8d9b0d9b1b3604d6c5ad89ad8b5b11b4cd6b1d08d9b16ce26cd8b66c474cd7331d09b5335b1750d9b16cc9ad9b1035b1ad86b635b05b4f23a63a7474e0d9b1b361cd8d9b02735b0dc2e9674cd1b36366c366ce046d8d9b0d6c6cd82d5d3346cd8d9b0d69ad1b3604d6c5ab586d8b6c474d9b0d6e31d0836c569b8ad1b35b0ad4e6d15a874cad4e55a8d9ad1b3615a9b4d8ad40
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrrllrll part_llrlrrrllrrrrlrllrrllrlr

theorem part_llrlrrrllrrrrlrllrrllrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cace5636566cac36566cac6cad3715a0
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrllrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3635b0d9b1b0d69ab51cb64e5d21ad35a35a0b66c6cd86cd8d9b06b4d5a35a6b435a6b46b4d68135c6b5b11b586d368da5b41ace58d9b0d5a9ab51b35816b4d6968da6d690da6b46cda0d59cac6acd86acd958d66ad0236c66cc6cd8d8da6c16cd8d8db1c359ac6c6b4d8d826d3396c70d9b1b361b36366c0b69e4731b368d9c1b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrllrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad39ad88d9c366b46cda0e5b26d1b361ab4d5a8dc9b02d69ad2d1b4da1b4d68d9b41ab3563659ac359ab1acd58135ad8b1c6d2cd6b48dca1b36366c366c6cd816b62d39a3698d69ad2d1cb4db48366c6cd86b36366c08e666ce386cd8d9b0d9b1b3605b4e8e6366d1b38366c6cd86cd8d9b027396c38e9b36368d9b06da0ba666d3a346b4d68d69ad810
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrllrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrrllrrlrl part_llrlrrrllrrrrlrllrrllrrlrr

theorem part_llrlrrrllrrrrlrllrrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrrllrrll part_llrlrrrllrrrrlrllrrllrrlr
