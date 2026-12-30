module

public import PeakReview.Proofs.MixM4.Part0038

/-! Mixed root 4, leaves 765237 through 785147 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrrrrlrlrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4da369d0d69b46d36836c71b1ab64d721b638d8e6c0e9c6d3a1ad4d68d5a6d0da6c5ad4d680d6c9b91b93686b4da36c9b40da761da386d36c8db361c1ad6c636c8e9b346cd8e6835b26d91cd8e6c0733a70d969b646cd9b0db581ad35a365b1b5a6b401b2d9365b2365b26b6435ac9ad91b2d9365b20366c6ce1ad9b06ad36c706ce366d0d9b16b4d68732d9a41b9368da6c35a6d1b4da06ce39c366c6d8366b46e37076371b0399d386b535a35a6d90d69ad1b4d680d96c9ad91ad935b21ad935a365b26b64036746b5368db1c6369d1b53a21b3a669cb940
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd366c39c2da71d386d38da741b63c135b1a5b3636730e62359ac736385d38e98da7474c366c6cd831b6c362d9a74cd86d8db043669b34731b38d9c35b383c706b634d9b1b361cc1b1acd6398b69d1cc6ce3986cd8dc136697336399b0db1c20
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrlrrl part_llrlrrrllrrrrlrlrrrrrlrrr

theorem part_llrlrrrllrrrrlrlrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrlrl part_llrlrrrllrrrrlrlrrrrrlrr

theorem part_llrlrrrllrrrrlrlrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrll part_llrlrrrllrrrrlrlrrrrrlr

theorem part_llrlrrrllrrrrlrlrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce99cc74ce983b583ae661369d38e98da7474e075a6cd06e99cc74ce983b580d69ad1ad3686d362d69ad072b4dc997289b5335ad1b50d9a5acc6cd8b66c41b4cd35a6d1b4c366c5ad3686cd8b66c4369b34d69c74c06d36369b0e66c6d360b9ad89c78c6cb4db6239ad89e06cd68d9ad04d5ad1ab5a1b362d5ad072b66c3b265cc88d69b2d1b62d3686b64d68d69b2d078ccd9b0e6d89c6b478cd6826d4e356b46ba5835a6b46b4e86cd8b5a6b400
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrlrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b358dcc6c36ad968366c6cd86cd8d9b0369cccdcc1ba86cd8d9b0d9b1b360366b1b3626d96c6b641b36369b4366c6cd81b363731b9c0dacd968366c6cd61b36366c03a743665a6b6646e26d6369b11b535a6b990db541b398b6a6ccd66139969ae646e239969b2d986cd89b58e65a6b9901b8b3658db169cb437159b8ac6b4e5b22d35ab45a0c36c71b5638d85b2d39b1686b569ad46c39c6c738e60b9cc71ab568d9b1b360e6d811d4d66b43c3c6365a6b647275359ad41b4d59ad437035a6cd86b358d66c08
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrlrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d364dab4d6a0d9b2d8d6c86db035b16c9cd9b11b366c4dacd680d69b46cba7135b21b3635a6b5035cc6d839b85ad98e6e09b3636c2e6c4738b98d73239b44d5b346b535a06ce70b669b361b63b04d9b16b63b1c2366c5ad98d9b1b3826cb635b23a6d6106acd58e6d1673a2c359ac732b4e715a0c35b358e1b1ad9b4635a6c1ad9b16c3635b36386cd81ce1b4da2d9366cd88da9ad35a1ba0d9b16cd89b4b646ad35a8dc4d9ad35cc80d69acd46b4d66b030
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrlrlll part_llrlrrrllrrrrlrlrrrrrrlrllr

theorem part_llrlrrrllrrrrlrlrrrrrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b35a9ad0db50db518d6b1b26d5a9ad41b39969ae6436d40d66c6cd86b4d8d69ad03366c5a6d4d9b11b5366c4dd0738b6a64d9b985b239969ae646c9b5366c41ad35a35a6ad423749b26cd61ad66b4636636d49ccd8d81736c4e398d6d169cdb11cd5ad0e0ec6d68239ba1b54c7345cd8d89b539966b990dd0d9b1b86cd8dc0ba6ad9b06d58dd0739c11cd6c4f0f18d59ad469cd6c47356b50f035a5acd61ab4b59b106b4d68d66b4399b316b6c4d683996cd86dac38d8e66b410
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrlrll part_llrlrrrllrrrrlrlrrrrrrlrlr

theorem part_llrlrrrllrrrrlrlrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4e8e9c35a746d3a0dcc6e16b9b135c87633670b6cd1b610d9cc6b4da35a76435a6b46b4da03a6731d938ec61adc4d968d6c5a735b10d6ce626b646b71365a06b636b627478c6b4ec8dad89e00d69b46b4e86cd8b5a741d8cd63b19b360ec9c6c763366c0e47538ea74366c5ad35a1b362d9b1074e8ea63a7474c39b3a706d85ad9b4e135b21b6730db0b5b36709ad90366c6b4da35a76435a6d1ad3a00
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrlrl part_llrlrrrllrrrrlrlrrrrrrlrr

theorem part_llrlrrrllrrrrlrlrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrll part_llrlrrrllrrrrlrlrrrrrrlr

theorem part_llrlrrrllrrrrlrlrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9a365b26ae64366cd8d96c0d6b1b4e3a63665b4e06d69b340d96c6cb646ad356a26d8d96c9ad906b4d9a3665b389b32d9c4366cd8d9b00d9a6cd87316d3369c3699ad3a0e26b635a2d9a6cd8646cb66c3999b360b699c9ad368db270713696b5a1b4b5b11ab3a65a886cd8d9b0e62da66b4e1b4e35a741d384d9b196cd8d9b0d23669d3361b636c19ad3a36b627835a6d1ad3b20db1ad826d35b0d6b60ba6726d33a61b840
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4da37389c35a6b46b4db20d5ce29ad946ad6c535b286d8e363356cd8a6b6503a675386b5368d5a6d435a9ad1b2d4da0365b26b646d93721ad35a36c9b640d98da5a6d1b366c4db581ad4e5a365c9b66c41b366c366b41d8e1b2d66b464d6cc8db16cd63c711ad368b66c4395acd9a326ada51b4b59ac732366c5b348366b3586cd9b0361ad68db30d5ad1b6c5836c6c3935ca6cb46b62d936d3621ad94d6a366c5b326cd06cd68d9b060
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68d9a6d90d6a6b46cb4da0d9b1b60cd5ce29ad946ad6b18e7172872b9c535b28d5acd629ad941b36366c136b1b646b58dad06ce19ad4d68d96a6d90d6a6b46b535a0e6d8236726db11cd6c6b643b06d8b64da36726d9ac06cd66c366cd81d386cb6a6369b16a369b16c6d5366c43665acd9a3272da647362dac68d9a6d85b20d69ad1b35a0c6d98f235ad1b660db31b60cd6c5a736474db13c1ae5365a359b45a735b10736b410
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrrrll part_llrlrrrllrrrrlrlrrrrrrrrlr

theorem part_llrlrrrllrrrrlrlrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab58d96b0ba6731b4e8f261b636c18d96d46cb691b2d98d96c88d9b16b4e86cd8b66c476336399b0ec99b1d8cd831d4e36b1d4366c5b3626cd8b66c40d69b3476385b4e8e98d69d1b4e0db1d826da358b669b361ce11ad8d9b0d99ad82ec99cc6d3a3a61b36366c18db16d61b62db11b3366c3666cd820
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrrrl part_llrlrrrllrrrrlrlrrrrrrrrr

theorem part_llrlrrrllrrrrlrlrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrrl part_llrlrrrllrrrrlrlrrrrrrrr

theorem part_llrlrrrllrrrrlrlrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrrl part_llrlrrrllrrrrlrlrrrrrrr

theorem part_llrlrrrllrrrrlrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrl part_llrlrrrllrrrrlrlrrrrrr

theorem part_llrlrrrllrrrrlrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrl part_llrlrrrllrrrrlrlrrrrr

theorem part_llrlrrrllrrrrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrl part_llrlrrrllrrrrlrlrrrr

theorem part_llrlrrrllrrrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrl part_llrlrrrllrrrrlrlrrr

theorem part_llrlrrrllrrrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrl part_llrlrrrllrrrrlrlrr

theorem part_llrlrrrllrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrll part_llrlrrrllrrrrlrlr

theorem part_llrlrrrllrrrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d32e53a5b2745b6322d66c6b4d359853669ac6ad9b05b356a2366c6cd878cb66c16ad4d996c89acb64d9a5b32369ac435732d46cd89b91cd6ac386ce398db382d35d2d1b4d88d5732d46d3626dab01b85b62d35a369c9b0d6a6d8b46cd8b4da720c9b4cb94ea5b626d16da322d669cb4d35a614735ac38bc64d6ac6d3626daa16d5ac322e5a674c6cd8b4e9c8e9b49d064d9b1b361b936366c16ad4d69973220d66b3615b5a29b2b946d68ada5395a86b4d35635a6b46b4d60b59b1b34b5984d69acd85b5a22d66b1ad358d69a15ad3599ac29ad9a2b6b140
  decide +kernel

theorem part_llrlrrrllrrrrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d9a68e5729b4b51ad8b53668365acd1b32d59ad0359b1cd34d986cd3666b035a2d69ac72d346ae535a35a72d056b34d63566b46b35829acd8d69a6b30ad69acd850dac56d68a6cd8b946cd8ba94d66b46874cd35a7474c32d66c6b4d35a614dd315ad9a28d74cc65acd699a29b362da941b38d8b65726ad0d66b361b35a1b3869ad9a36b4370d606d8d368d9c68d9b1729b58d1ad3596c8db1367035a69ad3472b535a356a6b407362e6c45b362e5366b468d969ad91a6d36c0da996ada668a6cd8b946cd8ba5359ad2e91b3620e5726ad1ab4d686b6636b4370cda95b626ad40d9a6731acd6a34e70ea6d8706b4d358d5a9ad1ad3580e6c5b888
  decide +kernel

theorem part_llrlrrrllrrrrlrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d9b0d8ba6e136971ad8b691b36239969b38ba61ad9c4d686d3959b38b940db1c6b699c3a16ada668d69ad1ad35a09b3635b0db360b66b3846cd8b67135b3623a66d8e136a66b62e86d98d8835a6b46b34d66b02e65b529b362d46d98d8b5356d2d1b3621aba668e6d682e666b4e39864e716d4a366ce16d4c9b68d8b641cd6b413566ccb51b3627356b507355ccb50e1b3636636ce0b64d5b4b46e6362355ccb51b98d89b572b01b6359ad05b362d36b1b48d6ac6b626d8365ca6cd8b46d362d372c6cd88388
  decide +kernel

theorem part_llrlrrrllrrrrlrrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d9c362e53966b62e91b36239969b38b991b36274d56ccb50366b63a16ba668c9b3635b0db360b991b363670db360b66c4e966b62e91b663620d6b46b4d682d5d29b362d1b6362d35ac6d886e58cb56d33453574a366c5d4a6cd8b41c4
  decide +kernel

theorem part_llrlrrrllrrrrlrrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad8e8e99cb46b582d5ad3346e136cd8731753236cd874d9b05b537426b4ba366c5ad88db386c437499a6cb4dd2374986cd8d9b0d9b1b3605cb4e8e98d69cb472d36835a6b46b4d6826d4e36a6e38c6e5a0b966b4e391cdad046b998e8f266cd8dc36c6c1ae6c702e999ad3a3a61ad35a35a6cd04d9b1b361cd9b05b35a760835a6b351ab358d59ab02d5b4cd1974cd35a7474c29d32dac51d4cb73314dad1b17286b4e398d69ad1ad3839b5a0b5a6d1b4c6b4d68d69b41935b531c5d334d69d1d30c8d5ad33474d6b416d334d69b46d30c9b358b5d3319074d9ad04
  decide +kernel

theorem part_llrlrrrllrrrrlrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrrlrrlrl part_llrlrrrllrrrrlrrlrrlrr

theorem part_llrlrrrllrrrrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrrlrrll part_llrlrrrllrrrrlrrlrrlr

theorem part_llrlrrrllrrrrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b66362d4d66b62e46cd88e569b38b946cd89d355ad40d9ac5b5326d6c362d46d9c36cd82d93966b62e46cd8839b5a0b5729b62d1b362d36b1c86d4ad5b34535728d5ca6cd8b41935ab46d89b91b6b0c6e6362d35cb1ad88d5ccb51b3626dab01c5cb4d639a68d6a6cb46d8b4e68323566ccb51b362735ac1cd5ad0e1b66362d9356d2d1b3623566ccb51ae64d68735ccb406dac16cd8b4da9c8dac6d89b835a9b362d1b4d8b4da9b620c9cdac38bc64d6ac6cd89b6a1735ac388b9a6731b62d39a3a727050
  decide +kernel

theorem part_llrlrrrllrrrrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrrlrrl part_llrlrrrllrrrrlrrlrrr

theorem part_llrlrrrllrrrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrrlrl part_llrlrrrllrrrrlrrlrr

theorem part_llrlrrrllrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrrll part_llrlrrrllrrrrlrrlr

theorem part_llrlrrrllrrrrlrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd3599ac35a6ad90db1b43359acd86b6686ce135a6c6b4d1cb4d62d5a9ad06ad4d65ac89b34d666b0d5a6b2d906b46b4d366356a6b472d360d66b1b2d668359acd86cd9a0d682
  decide +kernel

theorem part_llrlrrrllrrrrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d2d35a3969b0d9b1729b8b46cd8b4db1c832d69a6b31ab4d68d69ac14d66c72d34d69856b4d66b0a3969b1b31b362d3968dab1b26d065ab358d69ac6b4d0a6cb535a65b322d66b3614366c5b4a6cb66c46cd8db0b66c4d6b46d886ad9b14d9728d9b16d629b362d9b10736c1b2b94d68d5a9cb4359ad16d689cb916d62b6c5366c5a831ad9368d9c9b0d5a9ad1b2d9b13720e35a69ad346ad4e5a3696a6b4116d6362d4d6c5b623566ccb51b3627364366c5b529b362d9b11b38d98db382d4d5d2d1b4d88370b5a9cb46d8b4d68752b6c535a8d5ca6d8b41939726c6e31ad36c2d9b1397236ac6d89b4196b3358d69ad1cb4d60a0
  decide +kernel

theorem part_llrlrrrllrrrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrrrll part_llrlrrrllrrrrlrrrlr

theorem part_llrlrrrllrrrrlrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad4e59cb0e5729cdad0b376160
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad668ad6cd14d9b45ca3596b1ab6691b58a6cd636b40da669b62d368db1c196b3635a6c6b4d0a6b4da5c8b66cd1472b4db19728b669ad34d9853596b46ad9a46d628366c6c66cae4d5a86b359b0d66b439b0d68d9b346d686e1ab40db1c9b1ce31ab4d5ac8d94db1c8d66b361b35a1ce06b4d8d69a395a9ab46ad4d680
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3635a69b30b5a6b2d6135b16d622d9a6b335856b359b0a6d8ad9435a69b31ab53968db1a7306cd2d668d55acd886b5a70d69acd60738b9c45ad34da635a9cb46d634da0e3599ac6ad35a35a6c1359ad4d866b4d66c2236b1b8731cd8e1b2d8d56cc394db1b8359acd86b35a873606b5a4d96b48395ca72d1b62d4e686cd9b0adac5395ca36b456d8a6d8b506ccad66c4d9c6c5738ca0
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrrrrlrrll part_llrlrrrllrrrrlrrrrlrrlr

theorem part_llrlrrrllrrrrlrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72b53968da5a9cd0dad15b629cad46d8ad94db16a0d65aa738d2d990d99ac72d3639a686b36355acd03669b1ccd1b362e5369c8d6cd1b587381acd359a3569ad1ab35a06b4d99ac35a6b3580
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrrlrrl part_llrlrrrllrrrrlrrrrlrrr

theorem part_llrlrrrllrrrrlrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrrrrlrl part_llrlrrrllrrrrlrrrrlrr

theorem part_llrlrrrllrrrrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrrrrll part_llrlrrrllrrrrlrrrrlr

theorem part_llrlrrrllrrrrlrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b58d6b0
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3562d74cc535b1b46d6c16cd88d9b16cc9ad9b11b361acd697435b26b6640d66cd1b63b05b4cd369d1b4c389b362d7334646cd6c742d5b4cd1c4d6c6b46cd8d6c16cd8835a6b46b4d6836b15b36689ab91cada9366c5a1b334d69b46cc32d66c6b4d635a61374c56cd668a35733465b335a67309b362da9070
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad38e635a6b46b4e0e4d69b1ad31ad35a35a6b418d6b58e196cd359a6cc2356d3346e1b4cd35a6d1b4c31b4cb56cd10d69cb472d3721ad4d68d69cb41b5a366b426b4d68d69cb435d26c5ad4d683472b5a37235a6b472b5a0e2d69ac6b4c6b4d68d69ad06872d3a3a635a72d1d34e836b46b4d684d69ad1ad3a1ad35a35a6b41a3a66ad63a1b16d334d69b46d30d039b5a0
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e334da7478c366b46cd682e5a7474c6b4e5a3969d06e2359d33685acd699a3235ac7478cd97235cb05cccd69c74c3a6d641b362d9b1366c5b362366ac4369d1d8c6d3a369d06cd9b0d9ad05ad3968da5a6e90d6c9ad1ad365a0d69ad1b35a11ccea70db1b0b5a746e31ad368d69d074dac11b6c334d69d1b6b0e0d9b1b361b36366c0ba5a6e46e4c6b4e5a36969b906b4d68d69b3608da6cd8753639ad817333969d1cc3ac6cd6820d69acd61acd639672c0
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrrrrrrllrl part_llrlrrrllrrrrlrrrrrrllrr

theorem part_llrlrrrllrrrrlrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrrrrrrlll part_llrlrrrllrrrrlrrrrrrllr

theorem part_llrlrrrllrrrrlrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad4b656ca4d696ad35688d9b0d5a96cad949acb569ab11b360
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2d8d96c8d59ab51366c6cb64d96c83669ccd86cd8b664d9b16cd886cd99cce60366c6d85ad3668d26b35a36c6c4733a6365d30d5b361ab584d9b1b2e9c365b320359ccd15b366c29b358b651b3562dad14d9b45ca1b3a6399d30cd99ac6ccb5a684d6c66b366c22e999b4e8e9865acd35a69ad30a6cd62d6cd140
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb4da372635a6b46cd3720d66b1acd86ccb5a6b40d6d4c6b3635a69acc0e6c5cd88b969b46e4c6b4e5a3a5a6e41c5ad3635a635a6b46b4d683474cd5ac750cb669ad34d9850d69ad1b34db21ad4d68d96a6d073638ad5c9ad0d9acd6c1d86c5b2b5b345357281d4e8dac790d69ad1cb4d86b535a35a6b406d36c8cda6d1866b4d968db169b690d6ca6b51ad9365a0dad1b35a0b5c9ad1acd968752b5ab44d728d5c9ad0713966b91b946b4d68e59ae41b85ad358e5a635a9ad1ad3968320
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd366c3b1d82da74764e1ad3a369d0763b04d6b61ad17334e99cc362366c6cd86cd8d9b05b69334d69e46da4c36b46cd6826b62d6b435b16b6235674cb510d9b1d3361d8e16b4e8da7435a6d1ad3a0db1d826b6362e66c74ce9873846cd8d9b0e66c6cd82d69d1b69386b4da369d06cd9b0d9b04d9b1ad86b66c174cd3a674c366c6d820
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrrrrlrrrl part_llrlrrrllrrrrlrrrrrrlrrrr

theorem part_llrlrrrllrrrrlrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrrrrlrrl part_llrlrrrllrrrrlrrrrrrlrrr

theorem part_llrlrrrllrrrrlrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrrrrrrlrl part_llrlrrrllrrrrlrrrrrrlrr

theorem part_llrlrrrllrrrrlrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrrrrrrll part_llrlrrrllrrrrlrrrrrrlr

theorem part_llrlrrrllrrrrlrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ccdac4d6b46b66c468db386d9ac1c9ccd6b1c36c6c0d5b4cd1cda874cd35a746d30c6cd62dcb186cd670d74cc6366c5ad61ad66b41b36039b5a0da96d626b91ae9366c61b335a71cc33669acd3584da5b5a236b19acd6689ae90635b1ad6466d636c1ad9a35b0dc1b362e9359b5a16359c731ad6741b361ae58d9b01c6d398d99b0e5c9ad1b936c608
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3568b56d334535a5ac9ad8b66c46cd62366c5ad386cd8b66c46cd589d335ac74365a9ad640d9a73361cec16b4e3a635a6d1ad38326b66c35a2d5d334646ad9b0e666b60b59ad33919366c5ab586cd8b66c46cd588359acd856cd5a26d8ae46b662b6b1395c86b34d98d66b46b360ad65b1b34b59a1366b3615b35688d669acd8d9856cd8d669ac26b62b6b440d66cd1acd6a1cd8736b4386cb98d96c8d9ac4d6c6b35a8359d3346b2d935b321cd6ad01ab535a365a6d0dac56ca6ad472b94da5a80da6b5a466d35ad230
  decide +kernel

theorem part_llrlrrrllrrrrlrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrrrrrl part_llrlrrrllrrrrlrrrrrrrr

theorem part_llrlrrrllrrrrlrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrrrrl part_llrlrrrllrrrrlrrrrrrr

theorem part_llrlrrrllrrrrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrrrl part_llrlrrrllrrrrlrrrrrr

theorem part_llrlrrrllrrrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrrl part_llrlrrrllrrrrlrrrrr

theorem part_llrlrrrllrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrrrl part_llrlrrrllrrrrlrrrr

theorem part_llrlrrrllrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrrl part_llrlrrrllrrrrlrrr

theorem part_llrlrrrllrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrl part_llrlrrrllrrrrlrr

theorem part_llrlrrrllrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrll part_llrlrrrllrrrrlr

theorem part_llrlrrrllrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cad36568e569cad0d5a9ab51ce2b539c56a0
  decide +kernel
