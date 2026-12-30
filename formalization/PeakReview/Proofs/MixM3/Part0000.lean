module

public import PeakReview.Proofs.MixedTrace

/-! Mixed root 3, leaves 1 through 12679 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M3

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def start := Work.root 3

theorem part_llllllllll : start.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6dcdb41cd8b51cda6d0d9686f18d60dc6d8e6d42e51b39cd85a1b4dca1ab34e55a3590
  decide +kernel

theorem part_lllllllllrl : start.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d95ca8e65ce26cd2d94398
  decide +kernel

theorem part_lllllllllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cf0d69a9ace7861e8b4dd45e235cbb719c8ec0f0de44359b63a366d0736b606e5a3c1ace71c96c8b6ad11b97239ec9c0e6369c69ce3369b91ce0d6f28f035b1c1b6356d8f0e4738e34e7181b6a5c8db006b5359f383339b951720739c72a8e1b53a370df24c71b4cd9b4b3d271bc48760d7621b4ce5ccf25cb6c4f21e0c7b10366c0
  decide +kernel

theorem part_lllllllllrrrl : start.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7533ad1d835a74ecc0d9d1d7339c36703e83c7a87273c39c0d5e36c760f1e3b0398739c7631bc7406e71aa6d43738d2d90ec4eb1b99a572875aa3b5401d8f29e506f28f1969b2d46d68cad96a0d6cb46cb4d9681b63c371d398770ec0f4e879b078c6e36669dd0cd39ec1836c6ce7039b6861b64d9b350d8d9b61d334ea7476236730738e6366c6b4c1cea35a9ad430372a6d96a46b4b5a4d696b480
  decide +kernel

theorem part_lllllllllrrrrll : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b35b0e6731b33e19a1b8f0e3c7b070f4e8c747272da63b30d980db1ce1ab4d5a8d9ac0
  decide +kernel

theorem part_lllllllllrrrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cdc7385a6e36d0b9c43673c3c782d9b13ac755a1b5a36b05b3620e6e3c2d4dd473a172873965aa76332d940
  decide +kernel

theorem part_lllllllllrrrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce6c398dad1d35ce81cde073c6da836c1e93666e33c6d878378f0f1c039b38d78f0c79680dba741dc839b646d356ce71e0c1b356a35a72cce5981cd8e6d439cda00d6cc6bc61b633d87c0ef1ce3c036771c35ce363c41b73361e6640f27e36306d8db03996ee11ab95ce330d69e3c370e4e5e1ca606b78c8db1b95e2b403a69ce38e539b1cd86cda39b035b636c07b41b4f8bc4771c720f941cb6ce39c351e438dce1c1ad378f05cf0c372369ae5a61b90d6738e3933961b961b35a36ac00
  decide +kernel

theorem part_lllllllllrrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllllllrrrrlrl part_lllllllllrrrrlrr

theorem part_lllllllllrrrrl : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllllllrrrrll part_lllllllllrrrrlr

theorem part_lllllllllrrrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad366b43a75873ac0e6e3c0
  decide +kernel

theorem part_lllllllllrrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllllllrrrrl part_lllllllllrrrrr

theorem part_lllllllllrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllllllrrrl part_lllllllllrrrr

theorem part_lllllllllrr : start.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lllllllllrrl part_lllllllllrrr

theorem part_lllllllllr : start.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lllllllllrl part_lllllllllrr

theorem part_lllllllll : start.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l (by decide +kernel) part_llllllllll part_lllllllllr

theorem part_llllllllr : start.l.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x73639b0e6c3671ccdc397381b99d8e8f4986b836c6d61cc6cd8d56a9acd01b63c39b0db1cce3da8718ed6867b0c6db46b0e3d860ea5d38735d44cf461b92e738635a974d64c074e366c0798eb506b2d693b16b4a35b0d69ad33540
  decide +kernel

theorem part_llllllll : start.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l (by decide +kernel) part_lllllllll part_llllllllr

theorem part_lllllllr : start.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x73639c369c9b1cd3703716cd89b1ae3639ac6e0e9b473a3aa7540d968732d9c4d728e67386d8d8e67381b362e5037331e4ce9e586bb18d9ad9ce1b98763807639acd60dcdac06e6e839e3806ce7168f19e8d6be87d07272839b56ad03e1c37a38606cd9cad0e5b306ec35a6f16835b2c6adb89680
  decide +kernel

theorem part_lllllll : start.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l (by decide +kernel) part_llllllll part_lllllllr

theorem part_llllllrll : start.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1acf36168f169d9b0b439ad1d86cd6399b1c73375a2360ec75a81b31ce359ccc3b0d99b347339d68c363669b3b4367581ac1b3a730eab540e71a60db472d37370b506ad4d666bd1340
  decide +kernel

theorem part_llllllrlr : start.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7363966c36c6cdc0e96f43ae71c88e70e79e06b9e1f0781bd0f2bce390c0e572e56d3913c8e41bce2707a3d0e59eb493aa1378721ae395cc3c7d1c1b3a3ce1f06e5e1e7007d3b206cb71c63974e239ad693d20db3351b5a80ea746ee439794ece390d0e790eb1e51cd9c738ec39c3996c06cd9d4b65ce240d786ad5680eb1d1d8e1b578b8d8d7a310f4f42d3c50eccf1e19ad07d4c7aa1b1b4c0d7a3074e8e9b60d6b1e52d4f16cf315b4f2437507a7511bd0b4d41d3a01ad68dad89b46b40
  decide +kernel

theorem part_llllllrl : start.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllrll part_llllllrlr

theorem part_llllllrr : start.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x734db0e71cd8366c78e7b8643e0c6cb9c4d8ea6e91ad9ce198d9b38d4c1b8e7a06d0366c6b3c586f1363c786d8d9af130ec1b06cdcd40
  decide +kernel

theorem part_llllllr : start.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r (by decide +kernel) part_llllllrl part_llllllrr

theorem part_llllll : start.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l (by decide +kernel) part_lllllll part_llllllr

theorem part_lllllrll : start.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce336c786749e99a67323aa39d06ad9c6e1bb0738ec237c3c1b3d83b1e1dc3c1cd96b358036da6a1b39b4d7203768786e36d827a8cd6b67046cd6e26a35a6cb94e7140f2785d8f4e0db5a0f446b95d8b6c4f27104dc67638756e30735b0ed078cd1ae63af160dad61cd5ab40d9b06ce666e31ace583aa8d9ab99a35733341875ccb643c3d1c3535e33c4e63a5c8ec59861bac3d0f0d4d5b3358d618e55d481e93caba521bc596b5a4db225ba521aad54d688
  decide +kernel

theorem part_lllllrlr : start.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad3673836b1ce8e790d78f0771836c9b5a19cdcccd0dd01ae7518e7615e2d36738738c365729ab9436a41b9d1989bc763e38d06e9c1cda8f0f183731d473e2f1350e3d1c1e33b1dc0d738ec3ad039b3781b9c781b36a6d40d78c6dd87879073bc0f0f3c1de03c9c7386cd9b46cda0e71b358d6b00359cdc37839c61b8e7834e7386dd03c7867c3835a749cda6b41d3a34f4e01b9718d5ada63a06e663b1f073872c769b43ce0e83a72ad6d38e707400e73b2363d1c346e374e3986b5d8db0f41bc41d374873c8c06d69372a33a6b9a66cc46b80
  decide +kernel

theorem part_lllllrl : start.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l (by decide +kernel) part_lllllrll part_lllllrlr

theorem part_lllllrrl : start.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d9368e9369b39474da0e9d174eb4c26cb991d3394e5d2672b994a29e3c2e6d1cdb04e7387705b3635a6b4366b35823a747a743391b3a5d21ad3b1635a6b43d19ce326cd738678874e34ea4eb399678e206c6b94f9c508d66b1e9723b83d7c4c8ed40cde2d1e707d3a2d1d5a06069b38e5c8d69b1cb51b4e2d6c703540
  decide +kernel

theorem part_lllllrrr : start.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e5a372e43b1c3b1b5874ec0e71b58db217a7509aec4d68e5a762f11d3b0b69d842da6cd8f169e2c11ada4bd3684d96ba496cd69d2c6b4d421d368d3d86e90d66cd1cd39a1b8e26cd63969e2e435e31c738da760db2e4038d72d1b478c9ae4cf36136a5da23c97948e6c69b346ad984478b4e6d3585d88ee169b359ac2e73610f1c674d9b0e96bb1e0f283b1ba6071d636b0f1c66da76838371bc643e169e2c7a70bc4f2b985da21da3748f0da7361d83999b36390d6c6e1b389bc8e99b36381ab9364dca6cd9701acd506b4d9b0f17631b1cdb4c3b0e6d8760d80d80
  decide +kernel

theorem part_lllllrr : start.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrl part_lllllrrr

theorem part_lllllr : start.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r (by decide +kernel) part_lllllrl part_lllllrr

theorem part_lllll : start.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l (by decide +kernel) part_llllll part_lllllr

theorem part_llllr : start.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1cdb0e7863a764761b6a386ad4f4785ad9b0db08e56ca70da9b518738e63b271ce0e745d98db309b2e744733398d9ad46b93b3a06cf40e6ba4733673877063666e370e71ce0d80c78cb6b1c4dc5d3688e669b93986ce34d9cce631b38181b3371b8366e4f21ba3738f0d60ef40d6b1d1bc386b6713a8e678ce61b9807638e6783d9c346ac6e9c35a1ba07963b8dc30e9731d722e581b92d93e4a69ad9693806ce364dae2746ce34d83666c9b370b67361396c9a35729d640e671ad65b00
  decide +kernel

theorem part_llll : start.l.l.l.l.ok :=
  Work.join start.l.l.l.l (by decide +kernel) part_lllll part_llllr

theorem part_lllrl : start.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e39b61ba478d83a761e87a361b3963e169cd723b1b3582e6db043763c178ce9ad61d2ec47a374838369b3c5874b78c40e6c6cdc1cb9c366cc2e9b3611b36366e36c0dace47a46cd9a74e2739c3d841b358da87a2738eb63470d66e64da0f180dc73869b36c36c6d83b46c706cd8e70f163736361cb4db1ce1b06d968db2d07a36cc3d0dc40
  decide +kernel

theorem part_lllrr : start.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1dc3c3b4760f36c1ce7076723b360371ce1b361bb1e0dcd8ec0db8e70d91b399cc6cd80da6ec781b9635b38d9c01ce8e70e71b0e71b361b8d9b06cd8d9b0d69ad072d935b1e0d9b1a9b3606b71ce1cdc0d9c66cd6366c36c7380d738e70dc6c1ae6c738738d800
  decide +kernel

theorem part_lllr : start.l.l.l.r.ok :=
  Work.join start.l.l.l.r (by decide +kernel) part_lllrl part_lllrr

theorem part_lll : start.l.l.l.ok :=
  Work.join start.l.l.l (by decide +kernel) part_llll part_lllr

theorem part_llrll : start.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e33b463b361db075a30d9b1b635cc1b6366d81b363c675a274ce98366c6b366c06cd8e71b0d9b86ccd98366b478cec78371b1ce1b6363b00d99b346ce366c1b363b1e1da31cd8ec3ad1803c71a6d8d9b0eb46d684de21b639b0e72f1439b1b361e0d9b31b3639c6763072d68dae5269bc4d0f06cd8d66cc39b180
  decide +kernel

theorem part_llrlr : start.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1bc639ce70ee0372c6e71a738dc03bb14f271ce6e43b821b9bc507636c3ccce709d6c46b46e7172b90dce8ce75a0e0d6c9ba4136c6cd872d68eb96271ad0872bb271c8e5e4f16ce09b7911b3b1a6cc367c53976209ba3c2dcc66cda1ad3613745adc9c35b3608e731ad8e9367060e72c7933ba1e13973cc26c6e39763c26d93c8e73860e7378a08366c6b9d19cae90d9cb9239e51acd43d21b370d9ce0dcf23939d473c83ca1d72c46bd29361b367587706d3c8cda9c0dcec8e4d9b661f0eb5883792c0e9c6764ce989b36793a3441d00
  decide +kernel

theorem part_llrl : start.l.l.r.l.ok :=
  Work.join start.l.l.r.l (by decide +kernel) part_llrll part_llrlr

theorem part_llrr : start.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce8f16c36736d0f06cd8e6c39bc61b9ba18db3a743906e369b600d9b361ae78639ce87c1b4d789b3ad10d9b3601cd73743c40
  decide +kernel

theorem part_llr : start.l.l.r.ok :=
  Work.join start.l.l.r (by decide +kernel) part_llrl part_llrr

theorem part_ll : start.l.l.ok :=
  Work.join start.l.l (by decide +kernel) part_lll part_llr

theorem part_lrl : start.l.r.l.ok := by
  apply Work.checked _ 0x1ad39716d368d6c8f16c8792e71b9368738b761f041d38eb43c35aec3a709ae9b9c11e32f4784d6ce1cda1b4976399b63c0d6c6b9086cdc69e8d82d9cda39441b63a71b671a1b361a35b5a2b40d74ae674973a34d692528
  decide +kernel

theorem part_lrr : start.l.r.r.ok := by
  apply Work.checked _ 0x1d8e34e761b835a7706adc68d6bc4d9a074ea1cb8e70db8e1b9e41b356cd06dc6c35b28395b286ced18ec675a3b03c7b07c1b4d9e9b0f035b8c738f0db1b1b1b6c36036c735ce301b636c3b1c39b1d37303a6754e86cd1b34e6c36a6a729b3568e5b20d6a6ad941acd639b1e1b4db623b906ce968ed0d69b39e0b647596b2000e79c1b67381d4e86ce6c7360d9b361ad60d99b1adc361ad34e9d8753ac1b06b40
  decide +kernel

theorem part_lr : start.l.r.ok :=
  Work.join start.l.r (by decide +kernel) part_lrl part_lrr

theorem part_l : start.l.ok :=
  Work.join start.l (by decide +kernel) part_ll part_lr

theorem part_rll : start.r.l.l.ok := by
  apply Work.checked _ 0x763b60eb0db8dc1c3669cd8e6c1b4cd6cd8366d83569cce70e67381ad9a06d8db0da70d68372b6528
  decide +kernel

theorem part_rlr : start.r.l.r.ok := by
  apply Work.checked _ 0x1d8f0cec4d99ad9b0e873a36dc31d9a681cb8e9c366b98736e41b367306cd6c7435b281ccea6395ad28366763c361b3a7439b0daec781e339b87836793b073706d8e719b30dc6ce74601b8da6ce6dca1e00e71ce1b39c1d8e3b360dac760e674c6ce61b34e6c3666a6ccd981ad8d4d99acc0dd8c6bb1d81cb39b1adb135a1b8f8a7640d966cd8d66c39c75380036672b9366b6466cc3ca764f2365ce39c13978f09cb7911b39cc20e71b9c5b0da3746c30e745da386cd974d8db1b08d6936a6e95186b80
  decide +kernel

theorem part_rl : start.r.l.ok :=
  Work.join start.r.l (by decide +kernel) part_rll part_rlr

theorem part_rr : start.r.r.ok := by
  apply Work.checked _ 0x734d8
  decide +kernel

theorem part_r : start.r.ok :=
  Work.join start.r (by decide +kernel) part_rl part_rr

theorem part_top : start.ok :=
  Work.join start (by decide +kernel) part_l part_r

theorem checked : verifyTree (mixNode 3) 120 (mixRoot 3) = true :=
  from_source 3 part_top (by decide)
