module

public import PeakReview.Proofs.MixM1.Part0048

/-! Mixed root 1, leaves 962365 through 982015 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrllllrllrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccbb1d135d32366cc6b66c16cd8d9b0d9a6cd826d8db0b59b361b366c10d7326b46b66c36cd0b59b361ad9b04ec745ad9b0dad0836b1d85ad9a36b4274e2eb1d11b36366c366c6cd8366c6ec71374c86cd8dca6c0d9a6cd86b366c1b36364d9a6cd809d38ba744d5cc8d9a6cd86b366c16cd8da9b0d69b3609b366c35b342d69b361ad9b040d6a6d1d3a2d6cd86d9a1365b63b086cd8e9c5d63a26ae9c41cae9c4d728d9b361ad9b06b4d9359b3606b668dac3669ad04d66c6d68eb0d6cd86d683b1d1b3820
  decide +kernel

theorem part_rlrrllrllllrllrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l (by decide +kernel) part_rlrrllrllllrllrll part_rlrrllrllllrllrlr

theorem part_rlrrllrllllrllrrlll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360db26e46e74373826e64da8dd8ec1b9c18366c6cd86cd8d9b06cb6c6d84d9b1b9c373820f3879c1acd3666c1b9d0dce0d9b0dd8ec1bb1d81cdcc366c360d6b30763b0d5b3436c6d86cd86e70dce0d9b0740d9b1b361b36366c1b3636e70f381b679c06366c6f387613763b081b36366c366c6cd8366c6e760dce09b36374e1b9c107b1d83d8e83666c6cd8d98366b66c35b3606b66b66c06ccd9b360d9b0f1b606d6cd8767036d9b0f380d9b361b366c1b8d9b1d0736c39b60d9b806ccd3669ac0f38761ad36686ec760dce0de1b83763b06ec7606e70dce0d9b0de0356b402
  decide +kernel

theorem part_rlrrllrllllrllrrllr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad9b361b366c0db366c366cd80d9b361b366c1b36366c366c6cd81ad98d6cc366c69b36340db366c35b3606d6ce1ae701b366c366cd8366c6cd86cd8d9b035b31ad986cd8d9b0d9b1b3600e8
  decide +kernel

theorem part_rlrrllrllllrllrrll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.l (by decide +kernel) part_rlrrllrllllrllrrlll part_rlrrllrllllrllrrllr

theorem part_rlrrllrllllrllrrlrll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrllllrllrrlrlrll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad6cd86e704d6e70f382399b63639b078e366c6738d9b01b30d763c26b73879c11cce6c66cd8e6c0d983b1b361b61b363b0d9e076366c3a6cd8366c746cd8ec06cd86cd8ce761b3c0d9b1c6cd8e1d8ece0ec766c036686d8ce6c7360d9e1e1b3b4367a0366c3671b361cec33c761e3b01b360366f387983763b01b76386ec7601b36366366c6cd81d8ec366c6cd86cd8d9b03c786ce33671b360366c66cd8d9b073b0e7981e6c366d366c03b1c738d9b0d9b360738e71b361b366c06cd8d9b0db1b0e9d9c1b363b36036c66d8d9b073cc3a76700366c6b1b3636680
  decide +kernel

theorem part_rlrrllrllllrllrrlrlrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3637326d90d9b1b9936c83766c3b09bb1d8479c3b0cd9b1b361b36366c13c785b36366c39c6cd821bb1c4dd323c719b636c36c278f0b66cd86cd9b040d9b1b4da1b36369b41bb1c4dd388e9c738d9b0d9b360738e719b366c068dca6c74e2d9b361b66c139c5ad9b0db36080
  decide +kernel

theorem part_rlrrllrllllrllrrlrlrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_rlrrllrllllrllrrlrlrll part_rlrrllrllllrllrrlrlrlr

theorem part_rlrrllrllllrllrrlrlrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8dce26d90d9b1b9936c835b98dce09aec7611d3a366cd86cd9b039c6ccd9b360351ad6cd876704d6e70f3823cc7619b36366c366c6cd8278f0b66c6cd86cd8d9b040d9b1b53686cd8da6d06ec761373a2366b35b3606cd9ac18dd8ec26ec7611ce366cd86cd9b039c6ccd98340d9bb1d83763b01b37a386ec7601b363668d9b1b36074e8d9b361b366c0e71b3366cd80ee1e6d81d8dcda03b1c738d9b0db1b6073c39c6cd8738d9b01b36366c366c3761b3c0db19b6366c1ba39d803669a6cd8d681b37386dc0d6e74373a03666b1b363660d9acd6cd81b359ac1e36c39e06e366cd86cd9b0371b3366cd80d99ce366c1b37078db806ad9a680
  decide +kernel

theorem part_rlrrllrllllrllrrlrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.r (by decide +kernel) part_rlrrllrllllrllrrlrlrl part_rlrrllrllllrllrrlrlrr

theorem part_rlrrllrllllrllrrlrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_rlrrllrllllrllrrlrll part_rlrrllrllllrllrrlrlr

theorem part_rlrrllrllllrllrrlrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x763b0dce1b9c1b361e70f38366c0e9d1ce366c3ce1d86cd80d9b1b361b36366c1b3636c9b50d9b1b64da81b36366c3671b360d9b1b26cd8da6d00e9d1e70f30d9b0f31d8738d9b0d81ce3b1d86cd8763a366c06e70d8d9b0dce1b9c1b360d9b1b64da86cd8da9b503671b361e70e366c1b36369b4366c6d368035a8
  decide +kernel

theorem part_rlrrllrllllrllrrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_rlrrllrllllrllrrlrl part_rlrrllrllllrllrrlrr

theorem part_rlrrllrllllrllrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_rlrrllrllllrllrrll part_rlrrllrllllrllrrlr

theorem part_rlrrllrllllrllrrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ae9d135b2366cd98d9b306cd6c6b604d74e26b51ce366cd86cd9b0366b635b0235b31d61ad9b0d6cd0763a359b05b36366c366c6cd8366c6e70dce09b363c9e443666cd86ccd9b06ba744db209d3a36b474399ce82d9a6cd86b4d9b06cd8d9366c6c86b366c35b360db26b4d410
  decide +kernel

theorem part_rlrrllrllllrllrrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb66cc6b661365b636c235b1ad85b36366c366c6cd8274e8b666cd86ccd9b0439c5ad9a36b09b2ec7446b98d6cc2d9b1b361b36366c13a6d85b3366c3666cd820d9a6cd86b366c16cd8d9b0d9a6cd826cd9b0d6cd82d69b361acd9b046cd8da6c366c6d360dd326e51b366cd86d9b0366ccd826cd8d6d9b0ece06b679c04366c6cd86cd8d9b06cd8db386d9c1366c6e760dce0826b66c35b342d69b361ad9b04dad1d616b66c36b42366c6d361b36366c1b363766c3b06e7604d9b1bb1d84dd8e206cd8d9b0d9b1b360d9b1b9d0dce09b363c9e4410
  decide +kernel

theorem part_rlrrllrllllrllrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_rlrrllrllllrllrrrl part_rlrrllrllllrllrrrr

theorem part_rlrrllrllllrllrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_rlrrllrllllrllrrl part_rlrrllrllllrllrrr

theorem part_rlrrllrllllrllr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_rlrrllrllllrllrl part_rlrrllrllllrllrr

theorem part_rlrrllrllllrll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_rlrrllrllllrlll part_rlrrllrllllrllr

theorem part_rlrrllrllllrlrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrllllrlrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ccda6c3666d360da6d1ae744d6c86b4da35d3a26b640d9b31b36706d3635a6d0d9b1ad3680da6d1ad935a1ad368d6e26b906cb5b31ad984d6d8db08db1b61b36366c366c6cd81d3a366cd86ccd9b0139c5b366c366cd826cb5b1ad846b98d6cc366c6cd86cd8d9b03a746ccd9b0d9c6cd8086d3635a6d0da6d1ad36835ce89ad91b35b31ad9837636c09ae9d135b2366cd9c366cd81b6c6b6040
  decide +kernel

theorem part_rlrrllrllllrlrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b0d9b4d8369b46b64d686d368d7389ad9035b31b3661b36369b4369b1ad3680da6d1ad35a1b4da35b26b41ad6c6b6135d3a23a746ccd9b0d99b3606e366cd86cd9b01365ad8d6cc26ba744763b0d9b1b361b36366c0e71b366c366cd8086d3635369b1b236c6c5b6c6d8374e826d8db0b66b635b06e9d040
  decide +kernel

theorem part_rlrrllrllllrlrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrllllrlrrl part_rlrrllrllllrlrrr

theorem part_rlrrllrllllrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_rlrrllrllllrlrl part_rlrrllrllllrlrr

theorem part_rlrrllrllllrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_rlrrllrllllrll part_rlrrllrllllrlr

theorem part_rlrrllrllllrrll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrllllrrlrll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b66c4d7388b669ab360d9ce19cce70e4766c63b363064eb61b398d99b360735b306ccd9b0e6731b360d9b0d99b361b07638e71b361b0e71b366c366cd80d9b1b361acd6366c36366c06d8d8d9b0e6c74e86cd8366c6cd86cd8d9b06cda366c366c6cd8074d9b3366c0db98399b31b19ce39c366c6cd836399b386c0db1b1b361b363366c6cd806b35874cd8e71ce0d9ce0e66c738e61b63a70366d46cde286cd8d9b06cd5d8c8d69a8d9b1b3603b368d9b4366c1d9ad1b35a1b360769b1b4d86b4d8da6d03ad3635a6b0d66c6b3580366c66cd8d8db1b06cd8e4d9b1b1b36360733b0ce6761b3b03a7619d3b0e76008
  decide +kernel

theorem part_rlrrllrllllrrlrlrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad9b0db342d66cd86b66c13b1d16b668dad08d9b1b361b36366c16cd8da6d4366c6cd826ce366c3669b360b66c6d361b36366c10eb1d16d9a3ac274e2eb1d11b36366c35cc69b360b66c6cd86cd8d9b04d69b361acd9b05b36366c3669b360835a6cd86cd9b05b34d9b0d69b3609ad9b0d6cd0b59b361ad9b046cd8d9b94366c6cd8366e51b356d8a1b36366c0d9b1ba64dca1b36366c1b94d8e5ad8ec1ce359c1366c6f19cf0209ad9b0dad0b59b361ad9a136b1d16d9a3ac2366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b926cd8d9b010
  decide +kernel

theorem part_rlrrllrllllrrlrlrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b98dc8d9b0da6cd8d82d9b1b361b36366c1359b361ad9b05b36366c35a6cd8236c6c6cd85b3636366c26cd8d9b0e66cd86c6cd82d9b1b361b36366c10db196cd8e26b66c3b0b59b361ad9b046ad4d9b1b1b1b4d85b3636c366c20d9b1b361ab63616cd8d9b0d9b1b609b36366c3669b360b66c6cd86cd8d9b046cd8d9c2d9b1b361366c6cd86cd8d9b05b36366c366c6cd821ad8cb66c64d66cd86db05ad366c366cd82356a6cd8d9b0b6c6c6cd840
  decide +kernel

theorem part_rlrrllrllllrrlrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_rlrrllrllllrrlrlrl part_rlrrllrllllrrlrlrr

theorem part_rlrrllrllllrrlrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_rlrrllrllllrrlrll part_rlrrllrllllrrlrlr

theorem part_rlrrllrllllrrlrrllll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrllllrrlrrlllrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1da3b436a3ad871e383ad1d6878c7668e3b47039c6b351ce39c1d9b0ce639c7380dcc9b646bc784d6e70f3821b4da8dac6f1c41e38cdb1b61b613c785b366c35b3608db19cd8db06cdc336786cdd01b34378a72b6cd87611ccdb199b363c2039c738766c1ce39c3b360799d386c3ad33a63a583b361d56b1ad335a601d3a2d9b1b4d86d36369b039c5b38c79b13b3630674aea5363959b0d5aa9cad6946ad4e56a00
  decide +kernel

theorem part_rlrrllrllllrrlrrlllrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7a2da9b1acd86b4da8d69b5035cc9d3cd8c19ab363668d5a9d2ba51acd6036cdc1b39c39b1b86d3636c6cd8074d9cd8dc06cd8d9b0da6c6d3606d8db0db1c6cc39ad8735b06cd8cd9b1c0ee37079c6cd86cd81dc736c0f3358d9b1b3600e6c6d86cd8cd99b36079b61ce0ecd8c766c6cd803669a9d2b53636680
  decide +kernel

theorem part_rlrrllrllllrrlrrlllrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6f19374e2371b6331ab66cd86db043c6b86e991da38d6d8f083c7866cd8d9b0c6db0f60cd9b1b361b36366c187363366c7360d999b38d9c0d9a1cd63c719b636366c30e716ce31b36037326d91ad6cd86e704d6e70f3821b9936c8d6b66c36d826b73879c10763b0cd9b1b361b36366c13c785b38d9b0d9c6cd82366cd86cd9b06cd8cd9b1c1cd6c39ad8366c66cd8c1ac3ce1d866cd8d9b0d9b1b3609e3c2d9b1b361ce366c11d8db0db0d9b1d86cd83b1b361d366c1b363a366c76036680
  decide +kernel

theorem part_rlrrllrllllrrlrrlllrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_rlrrllrllllrrlrrlllrrl part_rlrrllrllllrrlrrlllrrr

theorem part_rlrrllrllllrrlrrlllr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_rlrrllrllllrrlrrlllrl part_rlrrllrllllrrlrrlllrr

theorem part_rlrrllrllllrrlrrlll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.l (by decide +kernel) part_rlrrllrllllrrlrrllll part_rlrrllrllllrrlrrlllr

theorem part_rlrrllrllllrrlrrllr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b35b361b66c0d9b66b0db360366c6cd8738d9b0e71b360d9b0366cd86cdce1b06cd8d9b0d9b1b360366c6cd86cd8d9b06d4dd32366b6c784366d46cd81b36366c366c6cd836c9b51bce1ec0de70f380d1b64da8de38ed87b01a0366d9b0dce073738e701cf30d9b0e71b360d9b0f1c6cd8cd9878f0d9ce306cd81b37386e7035b9c37380e71b361b1b361ce366c39c6cd8366c06cd8d9b0e66cd86c6cd8366c738d86e3639c6c0d9b1b361b36366c1b4da8da9bc710d9b46cda80356b0
  decide +kernel

theorem part_rlrrllrllllrrlrrll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_rlrrllrllllrrlrrlll part_rlrrllrllllrrlrrllr

theorem part_rlrrllrllllrrlrrlrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7663b360ecda61d9b03b3475b07383ac7668766383b361e1e8f0767381cec39c0eb51d6c1cf170766c38e70756b0ecd83d1da0ecd871ce073c359e2c3b360f1e873879b1b803b4da369b4366c1d9ad1b3586cd81d69ad46b4d686b4d68d69ad03ad3568d66c3669ad1ad35803b1d61d4e19d69c3ad8e0ecd8d68760ec758758e076638e70cec761d8ec1d8e8e701ce3b0ce71d8738ec0ecd8c766c6b46cd80356b0
  decide +kernel

theorem part_rlrrllrllllrrlrrlrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6f1c39c6cd83a7436666cd98731d3a61ccb66360dcec1b9c1ce366c361b98f4e839c6cd8738d9b01b36366d0e719cc6cd86c6cd80d9b1c9d70ecc39c371ce06cd8d9b0d9b1b360e71b1d98738d8e71ce00eb61ccd99b360735a1ccce6730d9a6cd8366c3666cc6c1b3639c3a7473b06cdc03666ccd0
  decide +kernel

theorem part_rlrrllrllllrrlrrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_rlrrllrllllrrlrrlrl part_rlrrllrllllrrlrrlrr

theorem part_rlrrllrllllrrlrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_rlrrllrllllrrlrrll part_rlrrllrllllrrlrrlr

theorem part_rlrrllrllllrrlrrrlll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1bb1c4dd3886cd8dca6c13669b361acd9b05b3636a6c3669b3608da6c6b6d8784d79c3ce086cd8dca6f31c41cadb361d84d766c3b08ec66cd8e6c1b66c3b60d9b19b36366c04dca6ec711b53b1c5b3636c206cd8de63b09bb1d84366c6ec71374c83798ec26ec711d9b0f30d9b19b366c0ed87686cd8cd9826e993728ec746cd9b0db36078e3666c104
  decide +kernel

theorem part_rlrrllrllllrrlrrrllr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36369b0d9b1b360b66c72b6cd879c135d9b0ec21b363798ec26ec7104d9b1b361b36366c16cd8dd8e89bb1c4366c6e536a08db26d1adce1e704de63b086d4da35b9c3ce09bcc7610763b0b66cd86b66c139c5b366c36cd82366cd86cd9b06cd8e8d9b1b360735b0e6d8366c71b363818e996d9b0ecd8272b6cd879c11b366c36c366c6cd86d8d839ad86db06cd8e366c6cd80c1b4d8dd8ec26e9c4366c6ec761374e20e65ad9b0ecd826adb361e7046e70dce0d9b19b3630db61b6c1b363366c609aecd87613798ec2373879c1b3633671b3606db0ed8366c6738c104
  decide +kernel

theorem part_rlrrllrllllrrlrrrll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_rlrrllrllllrrlrrrlll part_rlrrllrllllrrlrrrllr

theorem part_rlrrllrllllrrlrrrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad8d6cc2d9b1b361b36366c13a6d16ccd9b0d99b3608d9b1b361b36366c1b36369b0d9b1b4d81b366c366cd8366c6cd86cd8d9b01366cc6b6705b36366c35a6cd826d8db0b59b361ad9b046cd8d9b0d9b1b360b66c6d3686cd8da9b413666cd86ccd9b05b36366c366c6cd820
  decide +kernel

theorem part_rlrrllrllllrrlrrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_rlrrllrllllrrlrrrll part_rlrrllrllllrrlrrrlr

theorem part_rlrrllrllllrrlrrrrll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b36a1b36366c1366c6d361b36366c16cd8d76389aece1d84366c6cdca08d9b1ccd86cd8e61b36399b0d9b1cd81b53728d9adb14366c6cd83672b6c7846b9931b36366c04
  decide +kernel

theorem part_rlrrllrllllrrlrrrrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8de389bb1d84366c6cdca0b768e26ec711d8cb66c64ed8785b36366c39b086cdca3672b6c641366c6e7137321b363729b416e53728ec7616cd9b0d6cd8278e2d9b361b66c10d9b1d32db361d84e5766c3ce082366e646cda86cd8dc6c1ccf15b36323a6cd0d9b1cce606ec71374e88d5d3636c26cb66cd86cd9b0437326e9c46b535736c36c20db61e16cd8d9b0d9b09b6c3b60b66c6cd8738d9b046cd8e4db1b1b6360d9d87386cd8ed8366c76c035878ae6c64ed87173366c36c2366c6e1b3c366c1a04
  decide +kernel

theorem part_rlrrllrllllrrlrrrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l (by decide +kernel) part_rlrrllrllllrrlrrrrll part_rlrrllrllllrrlrrrrlr

theorem part_rlrrllrllllrrlrrrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b636366c36e1b61b360b66c6d361b36366c1366cd86cd9b05b36366c366c6cd82366c6cd86cd8d9b05b368d9b990d9b1b3609b36366c366c6cd82d9b1b9936c86cd8da9b6410dce1b61b361b9c36c366c16cd8d9b0d9b1b3609b3366c3666cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36369b50d9b1b36820
  decide +kernel

theorem part_rlrrllrllllrrlrrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_rlrrllrllllrrlrrrrl part_rlrrllrllllrrlrrrrr

theorem part_rlrrllrllllrrlrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_rlrrllrllllrrlrrrl part_rlrrllrllllrrlrrrr

theorem part_rlrrllrllllrrlrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_rlrrllrllllrrlrrl part_rlrrllrllllrrlrrr

theorem part_rlrrllrllllrrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_rlrrllrllllrrlrl part_rlrrllrllllrrlrr

theorem part_rlrrllrllllrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_rlrrllrllllrrll part_rlrrllrllllrrlr

theorem part_rlrrllrllllrrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrllllrrrrll : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b9935d388d9b6c710d9ae646cd8355b36326cdb0db0b66c6cd86d8d846cd8cd9b1c89b36c56cd8c8c35b89ae46cb5b31ad984d74e886ba7135b2356d8e26bb1b6106b6635b30b66c6cd86cd8d9b04e9d16ccd9b0d9c6cd82366c6cd86d8d86cd8d9b0d9b1b06cd9b0d9b360d9b1b361b36366c04d9b361b616cd8d9b0d6c6c26d8db0b66c6cd86cd8d9b046cd8d369ad86d36c0d9b1b386cd8d9b0d9b1b36020
  decide +kernel

theorem part_rlrrllrllllrrrrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4da35b26b6435a6d1ad4d6c839c5b366c366d826cb5b1ad846e38b5b1b361b63613a6d85b38d9b0db1b1b36086cb6c71365b663ac23574a9b38b6c6c6cd86d3610369b1ad3686d368d69ad06ba744d6c8e716cd9b0d9b3609b2d6c6b610e5d3a26b9474e8b66cd86ccd9b04d96b6635b3080
  decide +kernel

theorem part_rlrrllrllllrrrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_rlrrllrllllrrrrll part_rlrrllrllllrrrrlr

theorem part_rlrrllrllllrrrrrl : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6bb1b6135ce88dcce70e9d826b5b361ae6c10d5b6389ae9d11b9c6935b366c39b6083666cd86ccd9b05b36366c366c6cd826b6635b360b66c6cd86cd8d9b046cd8d9b0d9b0d9b1b361b360d9b1b361b36366c1b36366c366c6cd809b535b0e6c2d9b1b361b361366cd86cd9b05b36366c366c6cd82366c66d8d8db1b06cd8e4d9b1b1b36360435b26b46ec760dce09ad935a36d8db06e9d04763b0d9b1b361b36366c0e71b366c366cd80b66cd873366c1b36366c366c6cd81ad98d6cd8366c6cd86cd8d9b0136c6b616cd8d9b0d9b1b3609d3a2d9b361b3366c11b3366c3666cd8366c6cd86cd8d9b0366cd86cd9b06cd8d9b0d9b1b36020
  decide +kernel

theorem part_rlrrllrllllrrrrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d368d6c9ad0da6d1ad935a0d96b635b309ae9d11b636c2d9b1b361b36366c139d16cd9b0d9b36086cb5b31b36704d6d8db08d6c6b616cd8d9b0dce1b1b3609d3a2e66cd86ccd9b040da6c6d3686d3635a6d06b7135b2365ad8d7309ae9d10d73a26b646cb5b31ad984d6d8db080
  decide +kernel

theorem part_rlrrllrllllrrrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_rlrrllrllllrrrrrl part_rlrrllrllllrrrrrr

theorem part_rlrrllrllllrrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_rlrrllrllllrrrrl part_rlrrllrllllrrrrr

theorem part_rlrrllrllllrrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_rlrrllrllllrrrl part_rlrrllrllllrrrr

theorem part_rlrrllrllllrr : start.r.l.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_rlrrllrllllrrl part_rlrrllrllllrrr

theorem part_rlrrllrllllr : start.r.l.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_rlrrllrllllrl part_rlrrllrllllrr

theorem part_rlrrllrllll : start.r.l.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l (by decide +kernel) part_rlrrllrlllll part_rlrrllrllllr

theorem part_rlrrllrlllrllll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
