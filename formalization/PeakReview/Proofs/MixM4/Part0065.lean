module

public import PeakReview.Proofs.MixM4.Part0064

/-! Mixed root 4, leaves 1276687 through 1296633 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrlrlllrrlll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b7266cd8d9b0ec366c6c768399b36366c1c6cda366cd83b01c762ec4e5d88f31e1d3a1b35a39b360eb0d9ac6e1d680e1eccd9875733066ce636e3360e43ce29ea7646e10cd6b4e399b360ec8d9b1b361d60dd8cd8e5c866b66c6cd838183a9d6266d8db0cec7618f271cc7670ec36c6d80d9b1ccc6b5a39c6c0ea756839d16769b43ce0ec7435a6ccd986b39b306e0763a334f3871b1e6c38d81a0
  decide +kernel

theorem part_llrrlrlllrrllrlll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b37a43a9ab657286e83a6b66c61bb20dc9c8d738cec7186ab53a70db4666e2c76c6c3ce035a6ad1ccb3958dc666a81d8eb472ab9a1ce3b1d00d9cbb61c3cd9c1cc7598f301b38b4d6c5b388d9a6e19b389d8cd6d18356ad1cad371c5b3206e3371ba1b60db19ccda6d0ec0d96d8e361ccd39b1b1ce01d8ea6af1686ea0ec9aec61bb207738638eb1b36368768ce1b33669b34366736606b34ec6cd8359b1cd0eb34759a06cd636c34dc36c7170dad61ad68da1ad8cc36669ad8d9b06ce1ae9d06d3539b433b0765a366c6b46cd83acd46d8d803a762cd63c68d9a6d8db03956ad1cb7186d8d8b8d63b459e2c00
  decide +kernel

theorem part_llrrlrlllrrllrllr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d97670e8766c363cc6b701acbc59a8dc59ac74d9b0ec580ece1d3a3e40e9d8669dc70f30db1b60d99cd686ccd874ec073363998e5cc766c38e6035b361ccd686e874ea31cd998eb0ecd36c1d9b03b36361d331b666c35ad8074b93968f67191cad76301eb347668668d5ce363a7180
  decide +kernel

theorem part_llrrlrlllrrllrll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l.l (by decide +kernel) part_llrrlrlllrrllrlll part_llrrlrlllrrllrllr

theorem part_llrrlrlllrrllrlr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrrllrl : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l (by decide +kernel) part_llrrlrlllrrllrll part_llrrlrlllrrllrlr

theorem part_llrrlrlllrrllrrlllll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b398e6636731cce60d9b1b346b68d6d036cd8e7186ad9b1b340d5cce9c366c1accd9b1b360753ac836ccd986b635a6b439b439b81ad9a6cc39b46e1b81cd66c734e61b3635a6b40eb46cd8d66c35b301e719b8c35672cd46b3539c1b4d730d5ad1aec6035b3639c61b53568db0d9d3680e71d3a1d8e8d873398e70e71d31e381ccd8d9b0d99b361ccb66c00
  decide +kernel

theorem part_llrrlrlllrrllrrllllr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6e333a71b6636c1b70d9b0e9d80e71b1b89ce3a70e71db0d6c03a9e719b20f4f30cd1db1ad873a1d3a3063ce33711acd4e68e59ac771b0ece035b1ad872b358d59ab01ad9b1e370c366b46b34d9a8738db1ad8078e39c36e46b61b839b1d8e1e370ee1dc039c6c7638e7606cb66c39cc7380766c39c3ad9b075b03ad875b075a63b3340ecc6dc1e1b8d8e5b86b81d8ed83b31e0e75ad81d3d8039c731d66c3c1e39c3d1c1b636c370e71cb360ec6d8786ce371b803ac76668669d5b31b83c35b5a1acd83ae6cc1d5b81da70db336406db30d6c370e9d463c73876c3ce0769b0e70d6d686ad800
  decide +kernel

theorem part_llrrlrlllrrllrrllll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llrrlrlllrrllrrlllll part_llrrlrlllrrllrrllllr

theorem part_llrrlrlllrrllrrlllrl : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b92eb3a6e0767381e6636b36606d99a35e35839d03667368726d873636337076668d6c6cd86cd835b358726d81b66c3670d9ce0d5b361c9b60e9b36366c366c6cd81d98db1ad1b3601b8d8b671366b61b866d8d88d9b1b1b636c36730e71b0369b361cd869b39c1cda36339b06cd8d98d6c6cd8371c39c6d8db035b1b361b35b0726ce7400
  decide +kernel

theorem part_llrrlrlllrrllrrlllrr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6db3346b66c6cc1ce873a8c36ccd86b6366c371b81ada6cc366367381b398d9ce0d99b361ce3a70366c6cd86ccd6c366b601d366c6ce706cd8d9b03b331ad8d9b0d9b80e719c9ce3c70e67663b01b39c3998e6738734e7006b6366c366d83939c6d36c0d9ad86e19b370367387331b36367381cd8d86d368d6c6b606cd8d9b0d6c6cd83670e71b636c0366c6cc6cd8d9b06e3874e8d6c6b606cd8d9b0da6b60d939c6d3681ab9c758db07636c3740d9acd61acd366b0735cc3746cdb1c036669b398e69d8db01cdb0dc1b4da35b1ad800
  decide +kernel

theorem part_llrrlrlllrrllrrlllr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.r (by decide +kernel) part_llrrlrlllrrllrrlllrl part_llrrlrlllrrllrrlllrr

theorem part_llrrlrlllrrllrrlll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llrrlrlllrrllrrllll part_llrrlrlllrrllrrlllr

theorem part_llrrlrlllrrllrrllrl : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cd69b361b366c0e9b35a36c0d5b33661b34d99b340d9b1d8e8c733639c7381b363673835b1cce606e666e2356cd36603b346cd9b0db0e1b59ac36c718735a6cd86b66c0e6cd68da07666c8d66d1ab4e706ccd6c6d036ccd986cd6c36c37039b36399cf0366c6cd81d6366c6cd86d366c00e6cd9b0da1d3961db1b0f381cd9b1b361ad366c0eb1b35b0da0d669b34d9b06cd639b34075a36c3369c67331b36336710eb46d66b066b64da38da6c639d86ad46cda300
  decide +kernel

theorem part_llrrlrlllrrllrrllrr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x74f30cd8e6cd8d9b0771b06d99b235ce0759ad8d9b03b34e6d03a9b66680d9b1b866d86d8d8b706ad9b30da6b61b60d69b61c9b06b3369ad83936738366c6d866d83b3346cd8d9b0dc6cd81ad99b30db1ad873601b8e2dc3656366b46c69b86d8e2e0d9b61b866cdd06e362d9b06cd8d9b0d9b360d98dc6d368369b361b6872737003d85a74b1d32ecd8790f38dc1cc76b43b37006ce2e358db1b19c6ce2c36c6c5b86ce2e1acd9b0e4db0e69b8670356ad1ad872b4dc716cc8d99b93600
  decide +kernel

theorem part_llrrlrlllrrllrrllr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrrlrlllrrllrrllrl part_llrrlrlllrrllrrllrr

theorem part_llrrlrlllrrllrrll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l (by decide +kernel) part_llrrlrlllrrllrrlll part_llrrlrlllrrllrrllr

theorem part_llrrlrlllrrllrrlr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad9b0d9acd83a7583a76618e9b4d6c36d81d639b1b06cd358d9b1b360d9a6b478f01b69ac6d36c0e9cd8e70356cd8d9b06cd366c6cd803b361d9c1b6635b3606b66c399b60e9d81d3658ec3b4da36d07371b039ada368763961d9b1b3683736370036d99b235b33660cea7666861b8ad69b33661b3636cd073b06d99ac356b4d683700d6ccd9b1b360d66c6cd8d9b03b331b66c6cc0eccd1ad9b1b307074ecd0cd3b3639b41d39b1b06ad9b1b360d9a6cd8d9b01b2d9b1b360d9a6cd9b03aa759a01d3d4eb2320
  decide +kernel

theorem part_llrrlrlllrrllrrl : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.l (by decide +kernel) part_llrrlrlllrrllrrll part_llrrlrlllrrllrrlr

theorem part_llrrlrlllrrllrrr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_llrrlrlllrrllrr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r (by decide +kernel) part_llrrlrlllrrllrrl part_llrrlrlllrrllrrr

theorem part_llrrlrlllrrllr : start.l.l.r.r.l.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l.r (by decide +kernel) part_llrrlrlllrrllrl part_llrrlrlllrrllrr

theorem part_llrrlrlllrrll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrrlrlllrrlll part_llrrlrlllrrllr

theorem part_llrrlrlllrrlrl : start.l.l.r.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cbb13750d99ce31b36399b06ccd98e9d81ced0738ce7613a71ce1e70e8f1d80d99d8dc31ccd8e9c73039d680dacd46b359ac19d98b6cd611d66cd1b36683b63703b46d83b34d9a35a6cd81cd9b346cd681d6a3ad00
  decide +kernel

theorem part_llrrlrlllrrlrrl : start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7d8975b1ad874d6c0ee8e07c9cbb38706cea740ec3ccd8db1b3618d6c734e607a6b61d3a01ec6ba35a1d0dc9c976356c6b34e61ccd6c740ee8e3600
  decide +kernel

theorem part_llrrlrlllrrlrrrll : start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cb4e5a3c9b9c0d6c746aae666a1ccdb1d039c6e8e3436ccdc46b36366c730d66c6cd36606b59ac35b1ad361ad5b00d672c792f1e0ed370791bc06ce2ce54d9b1a6ce30d9ad1b619b1b8d8b1b66b0d998d69b61cb0356b1ad86ce2e53671728d9b301b3c9f843aa72ada7172874eb074da39d01f1639ce1cd1e638766b46d839b6360da6d986d8d81cccd4e69b0da6c69b32c74db1b0f1ce00db339d186cd398f1ce1cc798e0d69ad1cab5366c00
  decide +kernel

theorem part_llrrlrlllrrlrrrlr : start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce726c74e1b71b0e6ce0f38741aab668d9c672a7398e603d3974e0e9c7640e6c673c31ccd8e9c7381b3636636b4738d80eb1d9b0e6ce0d9b361b36b0366735a1b3639c1b668d6cd80d9c59ccb1cd9c39cc1ae6c371b0d9b170ecda39b07371b801d8e59a798e873670e58d9b361ccd81aab56a367166b1d8d9c371406e2cd9b586cd873c1ad66b0da6b3583703b1b619cec31e638dc6e0ece1e47636c00
  decide +kernel

theorem part_llrrlrlllrrlrrrl : start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrrlrlllrrlrrrll part_llrrlrlllrrlrrrlr

theorem part_llrrlrlllrrlrrrr : start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrrlrlllrrlrrr : start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrrlrlllrrlrrrl part_llrrlrlllrrlrrrr

theorem part_llrrlrlllrrlrr : start.l.l.r.r.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrrlrlllrrlrrl part_llrrlrlllrrlrrr

theorem part_llrrlrlllrrlr : start.l.l.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrrlrlllrrlrl part_llrrlrlllrrlrr

theorem part_llrrlrlllrrl : start.l.l.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrrlrlllrrll part_llrrlrlllrrlr

theorem part_llrrlrlllrrr : start.l.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ba4ce5cc6c763b0d6b471b3636c06da61b38e5b0f1c768f036b635a06ec66d8e1b90e3666d8ec39c3b19b6381dc980e8e6575c9d0ecd9c6b80f740d99b1e8e39c781b969b074f99a8077260f4ee98c6275b38e39730747723aa1ca3a0
  decide +kernel

theorem part_llrrlrlllrr : start.l.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrrlrlllrrl part_llrrlrlllrrr

theorem part_llrrlrlllr : start.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrrlrlllrl part_llrrlrlllrr

theorem part_llrrlrlll : start.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrrlrllll part_llrrlrlllr

theorem part_llrrlrllrl : start.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7ca3c9ae47b179c73820e9d46b4d5d3a2875e26ae9d140
  decide +kernel

theorem part_llrrlrllrrll : start.l.l.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ba8e37470b64d5b8d8b46d1b8e2d366b586d85b8d88d5b8b41d4e356ce2e51b505ba8e374708d5b8e2d1ad8e2d9369ad61cd85b363a21d4d5b32d06d6359b2d0e9b5816ea363751b09b535ac39b0b5b1d135a6ce2d1cb4d9b16c86d4d672b416b58d9ad0e6d42359b8dc2d0d9cb1ad34e596b41b58d9cb066ce366d436738272cb64d69b45cb88dc71c66cce26cd8d9b0d9b30ce6c6c71835a6cd8b91b4b9366c7385cb9c20ce99acb91cad35a36665b21b35a399b4b9061b2d3a6d1d36ac16d88367169cd8d8b71b11ab71c5a1cda8dc2db1c4d6ad1ad3671721b36b05b35ad0db08e569d36b0e750b67102d5b8e2d1b39c3b0b64d5ac6b35a1cd6b05b363b0875356d8d8b41b5356d8b43a6b95810
  decide +kernel

theorem part_llrrlrllrrlrlll : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce356a6c3674e82d93966d1ad4d86ae5a35672d05d3b08dc56b46c74b4d8d86ad6368d9c5a6b46d066cc6b4d8d9b0db16a6d1b5360ce5ac9ccd6610f387615ab5a356b439ab5a0b46cda8d56b1ad439c6cda82d93566b62d1ab53a5a1acd68d59ab41738e63673820da9ad46b58d56ac0c
  decide +kernel

theorem part_llrrlrllrrlrllrl : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrrlrllrrlrllrrll : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8e2cd9c5366c6b46736362c366c736169b36370b1ad9b0d8d99b36160d66a72cb95a1b38b4e56371c719b638b40d98e56a6ccb946d61b6362d9c4d9b16d36235b4c1b4da8d5a72b946b5a068d6cd86cd86ccd9b0c764d3b31876636636cc58e74c1ad9b0da33666635a6c6cd8d9b066b4d635a30d66c6b66c1b31b34d635a31ad99b0e4d5b34d86069b3370b366c53b319ad88d6cc56b629cce50e569ab1b58d8b51b6362cd9963666d619b3620c366d19cb93a5728ec0
  decide +kernel

theorem part_llrrlrllrrlrllrrlr : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd5a8e55a9b4d8ce560d9ac6cd96833671b53686cd9c136c6c5a9b38d9b0cd9b1b611b3635b0e4d9b1b18d6cd86cc73366c306cb4da6c5b23965b26b63668d68cda6c419ab371b168d9c59ca9b336c2d9b10d9ad1b33965a830d66cdc2d0
  decide +kernel

theorem part_llrrlrllrrlrllrrl : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrrlrllrrlrllrrll part_llrrlrllrrlrllrrlr

theorem part_llrrlrllrrlrllrrr : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b362b66c53b19ad8a36c59ae62c74b3b143956a9ce36336714738d8b371c535b3866cdc2c0d9c395a738b946d1b362d9c4e96d88d686b58e8e56a6ce2e51b50723a6cc7629b366c366c1b358da4db1b606b9c393673618ec69b98c3cc6ce1ad9c31b3a606cc74cec5398e5729ad0d9b172a6b6335b11ae70cd9b14e99d20c399b3568c3a59e629b4b6b11b4b6b136c6b606ce70b399b6163cc69ae70b0f3166b66c2c6b58ce941ad8d8762d6c4dc8d68e95d29ae436c6c5b389ad8b66c46b986b66c2d9b13976235b036706d8d6c39c39c63a69d8a6cd9a366c1b3639369b603670d69cc74cd874cec5368d729b6341c87335ac60
  decide +kernel

theorem part_llrrlrllrrlrllrr : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrrlrllrrlrllrrl part_llrrlrllrrlrllrrr

theorem part_llrrlrllrrlrllr : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrrlrllrrlrllrl part_llrrlrllrrlrllrr

theorem part_llrrlrllrrlrll : start.l.l.r.r.l.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.l.r.l.l (by decide +kernel) part_llrrlrllrrlrlll part_llrrlrllrrlrllr

theorem part_llrrlrllrrlrlr : start.l.l.r.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x738d5ab46d0d9ce0ce5c98d56a6cd8b546ce2ce65366e19b38b06b58d5a6ab507274e8d5cad1b43673a0c3665a6ce2d9c46d61b362da6c4d6c5ccdc235ccc1ad68da395ca72b946d606ce1d4e55b6362e50db950e9b46da0d9c1ad8b39c6c58ec6ce1ad8b0db166b9c2c74b3b160d99672a6b8d8cd9c586cd8b36c6c58d6ce19b370b0369c3671729b362d9c46b661ccdb0b59b44e96b62366d306ae568dac3671729b38b71c46b581b380ec7457535ac39b50bb1d84738db1b4366ce0cdc71b8e1359b2d61cad354d9999b32d06b58d9b2d81a6cda356b46d60e66ce830356cb46b36c5a1ad6356732b5033d8a9cb932ea751ab5356a1b3a9d419b21cd95e70ec28754d5aa39ab5418
  decide +kernel

theorem part_llrrlrllrrlrl : start.l.l.r.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrrlrllrrlrll part_llrrlrllrrlrlr

theorem part_llrrlrllrrlrr : start.l.l.r.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e54ec55d4d6b0dd42ec50e6e7143a6d4736a0b9c7384ea6b561d4ea17629ab4dc5a36716a762dc4359b2d1ad366c5cc82d6b1ab56874d6b046b9c61ab4d9b16a36715ca9ad8cd9c50d6b1ab366c5a8339c6b58e86ce704d6c66cd89d33b11d3936c63674c1b362d366e16cd88d9b85b3626b98cd9b8419b2cdc5a8db16a9cce4359ccb46b366c5cc830d6b36a306e8e2d36a6b395a1cda16e8e235ac36b1ad61cdac16b63a26b4d9b168d5a736362dc6c43572b46b4d9c5a0b5ad1b35a1cd6b046ad96817c714ec55d4d5ad0e750b43a9b71c50e9b51d36a08
  decide +kernel

theorem part_llrrlrllrrlr : start.l.l.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrrlrllrrlrl part_llrrlrllrrlrr

theorem part_llrrlrllrrl : start.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrrlrllrrll part_llrrlrllrrlr

theorem part_llrrlrllrrrlllll : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d39977470dd470e61dc70de51c398ecb99b0e9c731d6c35b183aa7946aec5c8d5b370dc01d9c374701d93b2365b3790e6e86e0d86bb26d71b1b06d8e9d38180
  decide +kernel

theorem part_llrrlrllrrrllllrlll : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccbb61c3e1c74f303e49b2ecd8790356ad1cad3665b321cd6b40d5ccd1b3366c6cd81d64d5b4cd80dc786ea8f06ec8f03a9e61e1e31e6c7383c9a3acdb1b81d9a6cda03ab66c1e69cd81d998d6cd8d980736362db0dc6c5b0d99b36c1c9b39c1b3636c336c0d99cd869ad86cd8dc336c1b59a371c3673835b358726ce700d99729b8e2d9c46b4db1cc7306e362dc71366d86e19cd8d88d9b1b1b636c366c39c6d006e4e5a3771c3879e0e63b39b0767600e55b38b946e362e5366e19b63621b58d5a72b940d5cd8d86d8ce71b686cdc06dc66c399a6d8d8e600
  decide +kernel

theorem part_llrrlrllrrrllllrllr : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6f48e371c363a5bc1db0e39d81b9c3c973c81b3639b073e23790e746e0371c6ea8e1b1af31e0e6738373670d872b9c6cdb06ce0355b32e3561cacd4e71b19b61b38b06d63a355b2b635603a746e8754eacd435d500
  decide +kernel

theorem part_llrrlrllrrrllllrll : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_llrrlrllrrrllllrlll part_llrrlrllrrrllllrllr

theorem part_llrrlrllrrrllllrlr : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6d8d5ad1ae2d37887356b40d6ce31b3366c6e0764d5ccd80e6ea386e8e0ec74d9b0db163ce3707366c0f38dc1d366c1ad66c36673580d9c5c72b1adb0cd8d9b1706cdc336366c5c3ac6cd8d86da33601cd65d2cd878b363b8d87307953b88e55ae2e711ad9b1b0036c74b8f163b8d874ce0e71d3386b66c35b1c0d9969ae2d9c46ccd9b86d81ad8b8d9c58ec69b46b633601cd6c72cd875356b940d6ce31b3367386d81d9355cb3501ad66c3669ad60eb1b6683a9b6686e0e9b38e1d98e5c1da6b1b36c0e9b368da0766c6d83a726d83666cd8d9b06b363666cd803cd8d87386cd66c3669ad06b35b0d9b1c3a9b6681b35a71c74b1b35a38d67460e9b38e1d8e4db0769ac6b60e6ce3800
  decide +kernel

theorem part_llrrlrllrrrllllrl : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_llrrlrllrrrllllrll part_llrrlrllrrrllllrlr

theorem part_llrrlrllrrrllllrr : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8
  decide +kernel

theorem part_llrrlrllrrrllllr : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrrlrllrrrllllrl part_llrrlrllrrrllllrr

theorem part_llrrlrllrrrllll : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.l (by decide +kernel) part_llrrlrllrrrlllll part_llrrlrllrrrllllr

theorem part_llrrlrllrrrlllr : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b9b0d9978dd470dd91c3661e371c371c3663b1b5a3969b90e6b5a06d5a3666cd8dc0ec9aae56a0737470dd4701d93b2365bc8e371c361add476c180ec6f32366c0
  decide +kernel

theorem part_llrrlrllrrrlll : start.l.l.r.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llrrlrllrrrllll part_llrrlrllrrrlllr

theorem part_llrrlrllrrrllr : start.l.l.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8f1ce0f386cd82
  decide +kernel

theorem part_llrrlrllrrrll : start.l.l.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrrlrllrrrlll part_llrrlrllrrrllr

theorem part_llrrlrllrrrlr : start.l.l.r.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e3c362f1b3b323b06c763665cea747719ac1b3a9d03b073751c376470e639ab2ec6cd878c36c6c6b1e6c6c3a6cd80ece2d1d9872ad9b16ce2356cd8dc01e746ea1ce8dd401e5c93cb92365b723790da6c39721b2e9bc61bc8754db38b350d75381cb900ecf323b00
  decide +kernel

theorem part_llrrlrllrrrl : start.l.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrrlrllrrrll part_llrrlrllrrrlr

theorem part_llrrlrllrrrrl : start.l.l.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ecd9e81e47672db18ec66e03b3701b397a26c3b60db31e701cae717ac4d975b0d83ce1bac439c0f61e59356b63439b641cdc70766c74d6c1d36c3c1b2dc6c371ce1d6c36c700f86e535763c0e6ad9c66800f9397a239ccb9e3840fd198d6d360e3728f5b0d8e9b983a6b61b8366c766c361b3635ad86b6301ddc26cb6c6e074e8d96cd806b35b361ccd874f3074db30e0e9b8678c766c38ed87703ad86ce31d3730078ccd6b61ad8c74db3074db30f03731c6e86e8c6e398ecd86c3a71b87635ad803b26ec6b661c78807d1573c70bcba4f163b26cbae1b01c39b93963b26b6746071aaece1b1d3b07663c30f200
  decide +kernel

theorem part_llrrlrllrrrrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7e724e725d9bc83c839c6f3873841e707cd8f2790791adb19b873b0c3674e5a06cce974dc1d8cdc0d9e3e20ea6b96681d9c37470e63ab9c3a69d8d6c0eb46b2ec681de4703b668d9770d83ac9acb966c07670dd1c1ae6366c39d0e9d863b361c766c3b381d9b0ece0db31b36c03978e1d8e39d81f2a3ab99b1ca003f84e5d88f326f86e8e100
  decide +kernel

theorem part_llrrlrllrrrr : start.l.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrrlrllrrrrl part_llrrlrllrrrrr

theorem part_llrrlrllrrr : start.l.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrrlrllrrrl part_llrrlrllrrrr

theorem part_llrrlrllrr : start.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrrlrllrrl part_llrrlrllrrr

theorem part_llrrlrllr : start.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrrlrllrl part_llrrlrllrr

theorem part_llrrlrll : start.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l (by decide +kernel) part_llrrlrlll part_llrrlrllr

theorem part_llrrlrlrll : start.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ef05f9423fcb47a083cd68f0a7a8e34ad56b1b38ab586b4d56b05a1eda38a0
  decide +kernel
