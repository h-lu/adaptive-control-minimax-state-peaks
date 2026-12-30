module

public import PeakReview.Proofs.MixM4.Part0009

/-! Mixed root 4, leaves 195422 through 215298 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrrrrrllllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d66d86cd83d8ed03726f1b073a0d66b46b4d721ce8d99b381b4d5b0e6cd8d03c733939c1ed1b606d7361adc0f58eb406b934d9ac3c786ce368359b1b361cb46dc637381d4ed0d6b1ce1b638de0039e1b86f186c6cd8db0d9b1b60d99c86e8e39366738dc0d5c8e71cc6c9b8e9c399ce06cce6d1b01ae2d7263a5b3306b99c8cdb1c6d386b0e5a738dc366c1cb86e39d8371b60d9cc6cdb037471b30396b4c6e5a33786c6e386c039e38739c1e36c6c39b8e06cce4e71cd839c6e1b26cd9cc371cd806ce366d0d69b1b2e4e70366b86d3719b01b638e7386d8366e1b361b366c39b60e6d86d80e67386b6359b06d38e5a7383731b61b633c6369c00
  decide +kernel

theorem part_lllllrrrlrrrrrrllllrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrllllrllrl part_lllllrrrlrrrrrrllllrllrr

theorem part_lllllrrrlrrrrrrllllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrllllrlll part_lllllrrrlrrrrrrllllrllr

theorem part_lllllrrrlrrrrrrllllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ea2ba7646b371c369b1adb1c0757389ab6cd87301ab93a83a9d919753b30da6c6ce1ad9d837380ecb6cd87683669b5b0ec0374c764ecc1d98f3600f2e6265f1d876278e39838d0
  decide +kernel

theorem part_lllllrrrlrrrrrrllllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d9ce0e6ce703b364771b03b34766c1ea0ecd86e6c1b86b4e8d69d0d9b361b39c0dc6b546cd8d6c86e366c39cd807663b3436c6c6e386cd9b0d9ce039e3b0e6356ce61b3673a0366c6b5872d9b1b39c00371cb8e5c1d6cd86b6c06b9b0d7383a9d9079b0dce0e70d699d26d368d69b41b370db0e746d86cdb00ecc7661b1ad3a35a70d9ce1b9c0db1ad46b35b21ccdc6ce60d6cdb000d5d9b2739839b3639d80ecd1d9b0357b0ec3d8706caf4e1ec3b01cf281cea2b9d1b3639b8369c781db361ab66c0732f387b1c0e66c9aec3d380eb1d9a00
  decide +kernel

theorem part_lllllrrrlrrrrrrllllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrllllrlrl part_lllllrrrlrrrrrrllllrlrr

theorem part_lllllrrrlrrrrrrllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrllllrll part_lllllrrrlrrrrrrllllrlr

theorem part_lllllrrrlrrrrrrllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x764ecd83634ec9b335c879c6c6c84db8d86bc6e0753b30794ecc31d98ecd836c6c6e361ce3670d9b36036cd8d9b0d6cd8d8366c6ce586cd9b3600ecc6ccce5cc1e71b1a6dc39c00ee64c9e5798e61ad3b1e981d4eb41f1c6c303e5389c3b61e1b1accdac26cb5c36c8db1b1cc78f0e0d5a746caf14396b1369b3661ad1b8db086b95b361ad31b4e366c1cd699ae606d56a3cca1ab4d58e9d084
  decide +kernel

theorem part_lllllrrrlrrrrrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrllllrl part_lllllrrrlrrrrrrllllrr

theorem part_lllllrrrlrrrrrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlllll part_lllllrrrlrrrrrrllllr

theorem part_lllllrrrlrrrrrrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d8ce4e71ce0d9726b0dc6b4db06d86cdc26cdb1c366d383671ce36c1b8e6c072eb1397234dd272db11ba0ec71c9ba39d00e6726cb46da36366e13a6d1ce869cb90399a6cdc36e0d9c46ce5c99b04d9ce1cd86b346b98d730d6ce86b399ce03a761b58dad03a6ba46e1ba387370e0738e9c3673a0dc672730d9d8e1b361b3a39c6b60d6c1ad8d68d9b3a1ad399b01cec8eb46d6839c3d1ce1bc0e9c753a86e7401ce8d68d9b435b3a1ccdc6e06cd8e36781b6366cc36c71ae63c03669cbd1335c98d983a71ac6ccdc6e0dad0dc786b701acf45e266b00
  decide +kernel

theorem part_lllllrrrlrrrrrrlllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d6c8db4393667535b2360d635ad26b4d66cd83b06d35b4741b9274d96cd8d9c30d6c9b38cd9cc6cdc1cb40dad646d6ca06cb660d96b4da3469ab54d9a6b939435a6cd836b544d43a5ce324e5a74d7236374706c73573348d6a6cb66c6d8683751b5cb4836b6474d96e363078db640e5c86e8cdc70d6cc6ccd9c1e4f21b535b30e9ae903719d0d96c9ce34dce1d86ccc1acb64e71b1ce8d81d35a5b336630e9ab96606b64d99d8f0d8365b273363a66c0db2d99c91ad36696e36366c34073634d9c06e58b9e869ce38635b266dad0db50e6340
  decide +kernel

theorem part_lllllrrrlrrrrrrlllrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74e93a9d8c398f274ec61ba0e5c8d6c6d87568f074e8ddc073a39ad0e70f1b86f00f1c673b0d61b8d636b581b2d724e5aa1b633b1e1b0e71b1ce39720e5ac9d8b666cc607336c7835ad0d9b61b8d66c1b35b0367386d686b8d9ad0d6c6b366c01d35b2363a6b646c3666cd8e70ec1b3a35a6d86b5681cb6c6397486cb6670d9c6d8d8db035c9d2db18036c6e361b3c1e4e86cc6d3c36369ad86d61e381d39c8e760e9e0e96b31cb4359ae61b8d6d06d0e5a6caf1474b99986c6e39c369ad86d8db80d71b35c0e5ae386b5c00
  decide +kernel

theorem part_lllllrrrlrrrrrrlllrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3369c6d8f0359b1cd8da7603a6b46c735a360db46ce61b6374371b3b01b8db0e9e1b36700de70f3839d186bb61e9c1b8dc0738ce71ac36b475c6cc0d972e49cce335b1b386836738761b38e6c73836c71b370d6e00d99d38c738d372e41ad64e716ce366306b98eb0da6ce70738d6c6d800f331b671b06cd8e98d66b8735a06ce70d9b0d9c6cdb06d60d9cc6b61b36760d5b2d01ae64e7387cc76074ec31ad6339d86369b47334d9ce035c6d5c06ce70f70d6c0e69b1d3a0d699b8d70c6d8e8d9b46cd81cdc33a746369b61cb570d6e000
  decide +kernel

theorem part_lllllrrrlrrrrrrlllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrlllrrrll part_lllllrrrlrrrrrrlllrrrlr

theorem part_lllllrrrlrrrrrrlllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad9356d8ec367035a6c69ad3968dc0d9ce1b1cdc26ce70d9cc35c6cec1cdc039975b86c3478d9b83ad399cc0e9e8356b26cd684f19ce1b99ce1cb81b71b83b98d6e01cb92d99b386366c733668d9ce0355ad31b4e66c00ec9b8d8d396c86d6c791a6b35a20e9c9b1a69b2f13746e1a1cd39b239d0d6a4d694da9acd66a1d366d07a884
  decide +kernel

theorem part_lllllrrrlrrrrrrlllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrlllrrrl part_lllllrrrlrrrrrrlllrrrr

theorem part_lllllrrrlrrrrrrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrlllrrl part_lllllrrrlrrrrrrlllrrr

theorem part_lllllrrrlrrrrrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrlllrl part_lllllrrrlrrrrrrlllrr

theorem part_lllllrrrlrrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrllll part_lllllrrrlrrrrrrlllr

theorem part_lllllrrrlrrrrrrllrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x739b43d1c63c6a36d1ad8d9b0735ac3c361cdb43c660da6b986cd8dc71cd8dc06b58d674acd60e5d4e81b8e9ae60e9ad8741b398f19b68e0d99b386da3639b0e66cd86d86e360359a6acd86d68e33c3958d6b1d866da1ccce06b6368e56733351b3660369ad1b363c66d8e06cd6359a6b3435ad8e80371b1b1b4d6c36e0dc6c1cad3726c67321ad8e66ce0e66b5a0e6d1b5b036731b63c369b1b606b4d6c36731b36606b636730dc73366035b631b466d38c6b6336672e6361ad0e5ad8c3d1b835ad8c6e4700
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7370dc335c9366cd86d8726dc363436b61b395a7333941b8db60726ce369ad61ba0d1b36399a395e331ab946b7318e8d78c70366c6b6396839b586c366b61b36359cad06e366b606e380
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b66368d39e30db1c69ce435a6d1b86db31d06cd98d8de30366c73361b3371b06ce1b36399cc399ad3681b36366c366cd836636e1cd6c3c06b66c6cd83671b34d9a3666cd80d969cd9b06ce359ac735a00e57331ab51ae70e35a61ad98da339b47366c1b68e0db1c5b8db43c60db471b4e66cd81b5b38741b4e39b5b03763803969b38b47670b93a746e17486d63969b38b90399729ad46d34e726c1acd9b0dac3371b86371c5ad3a23c6da387391b636b1b0e73806cd8d66ad0e65ca6b51ce39358d6c6e61cc738d01ab5a39672d0e6d680
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cad36c7173236726c6e8d9c39c839c716e326cd9b0d9b0b9b61b846e70d9c371c8da7336706cd730dd81b6c36c6e00dac6ad3999a86b365728dd1b19ce273366c368dc70db46c720371b6ac1cf036b46ad36c71728736a1acd9a39c6c6da368e70366b1cb4d66681cf0dc0
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrllrllrlrll part_lllllrrrlrrrrrrllrllrlrlr

theorem part_lllllrrrlrrrrrrllrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd6c35ac6b3668371cd6c0dc70dc6c6cd9b0db41c8d9b1ad1cad35a39c7306cd8d9b1cb41b35b0dc1b368d9b1b358366cd6836d1c0
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrllrllrlrl part_lllllrrrlrrrrrrllrllrlrr

theorem part_lllllrrrlrrrrrrllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrllrllrll part_lllllrrrlrrrrrrllrllrlr

theorem part_lllllrrrlrrrrrrllrllrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x76363e1d83b4d8799c1e8f80d69b1cce706b396368e71d380e569ab46d8d8cdc98d6cc71c9b38d06cd8d69ab41b38dc6c39b1b1ce5c36c0d66b46cd8d66c0366c74e1cd639c3b87701ae358d99b4734e606b6395a72b50e6d81b66c39c7638366b1acd359ac1ad8d99b38039d19e2763c3c783ac75878f01ccce536a39c6d8e0d9b26d86d31b36c1ad636c398e6c1d9a36c66d60ed1cc6dc0359b1ad36686b394d6a369b46cd939c806cce7618d9b1ce1d8d8ee1d80d69ac6ce61b638d3998d97323671b98e06cd8d9ac3569ad1b34e726c00
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b360d9ad8d9b0366cd86d86b6366c39ad80d6c6b8d8735b06d8e1b9b4369b361b680d99b31acd8d9a7381acd9b0d9b1b39836c6b366c06cd8d9c35b1acd6835b46cd366c1b366d00
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrllrllrrll part_lllllrrrlrrrrrrllrllrrlr

theorem part_lllllrrrlrrrrrrllrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e66c6e30d69b1ce4e68f2706cd8d5a6ad06cda366c6ce60359b3639c6c1b3635a6c366cd839b1ad8d9b00dce39c3c71e0d69cd1b363b1c0758da6c738d86cda3669ad00f2dc31b89cd99c3c69c3b8db0769b039b6358e781d3671b606d9b1b360d59d8ec036c719cc9b8b661ce36c706cd98db439366c6e1a3b869b68e439c6e1b361ccd9c39b439b1b801bc786e1d8ec30f19c6cb87963ac1d8e5b83b19b83b3636ce06e6c6c06ad3568e673836716ce2738d369c61b638dce1b401d68ed0ce751374e387399c1db60ecd81d9c6cc73b039b4e37036cd8d6c1b9d00ee1d86e1d67236d9831ce33999cb1ccce5839b538e1d369c70799b583b4d800
  decide +kernel

theorem part_lllllrrrlrrrrrrllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrllrrl part_lllllrrrlrrrrrrllrllrrr

theorem part_lllllrrrlrrrrrrllrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrllrllrl part_lllllrrrlrrrrrrllrllrr

theorem part_lllllrrrlrrrrrrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrllrlll part_lllllrrrlrrrrrrllrllr

theorem part_lllllrrrlrrrrrrllrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d66cd83696b638369ad86e90d99ccd8736363672c73606ce635b0d9b386b5b01b363666cd8369c6b98db00d9b1cd639c1b8d9ac1b389b366399a6cd8e7035b1c6ccd9c6b01b358e6b0d69b8b86dc3c5c0d69b8b61ad936699b0366c6cd6139c6c78d8e706dc3c670f1ac39b4d686d38f06d8e5c07336c70d6ad8366e1ad361b3939cd8365e26ce0039c66a738d1ad8d8e4da6c6639ad874d86da38c1d38e4e7198d9b1b1b26b535b234d80
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce335b1b46364dc71cd9b0f06cc35b1b361b4da86c9b3631b368d9b1acd5a0d9b60db47035a751a6cce668d99acc391ce31acce4d69a6cce63583659a9b334d9b19b20d9b139c73a1a0
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b6366c367360da70db61cf06d3836d19acda30d6c6cd873707368d86cd8d9b0d9ad835b1b361cdc03666cc76363b186b698d86cd8d9c3a6c76360d9ad31b606ce63671d8e0da6e1b38d9b60366c6ce61b8d9ae01d99b2365b31ad1b3364e6731b38e6036cd8d986cb64d6c8d66b1b36366c00e6e1c726e38d1d32da711b8d9c39cc37386e6361b8da701d8ec34ec761cec0d99b63835b19b3635a1ae4369b36346dc36d1b81ae4da71ad868d9b4d86cd66cc36e003569b638cf191cb9b361da0e8d5b68e306ccb664d9b361acd8d66c1b8e6c1b26d369ad0e736830d99acd8d9a6b0d9b1cb41d986ad9b1ad3586b4e6730606d63c99b435b8cf18c6cb66c66d8e1b00
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ccd364d698db1b31b63a61ad98da0d9b1b1c9ad8d9b0e6e03a9ad3359a6c87666c35b31d1b4d6366c6cd8036669b26b358d1cce70d9b0e6c4753569a6cccdc40d9b19a6ce7186b4cd36736304d5ca6e39b0cd3673686d8721ad9ac6b468ec8e5ad8d66b0e6c1f106ab6c6b61acd586c9a8d5b34d9a366c3691d941d4e988
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrllrlrlrrlll part_lllllrrrlrrrrrrllrlrlrrllr

theorem part_lllllrrrlrrrrrrllrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1db0f0d34d6d36c37068e6c731b26c9cce9c367383670356d8e391b2763b0e70e7136660e96ccc4d9ce31cf1c1b366c68db1cd6c3606d8e34d9cc6d86e21ad8d9ad08e6cae539e199bc38874e656d8db0d307a236e8e19bc709b39c366e0e4e786e1a1cb6c6d873a0e4e5d3a3741a3b1c798e70763b0e9d81b4d86d6c36ce60ed8766c0dc701cb937197323a9e4678f0ce761b8360739c36c371b6361ce70366d86cd8738db07368d66e360d9c6b6370366ce61b369b00d9c6c738da36706cdc35a6d0d9a736c1b2d63c673007359b38b9439b8cb94f46d6c1cf0673d0dc20dd46d6b480
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrllrlrlrrll part_lllllrrrlrrrrrrllrlrlrrlr

theorem part_lllllrrrlrrrrrrllrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x732d3a65ca39d86c66f18c6b36c3634d9b361b61c8366c6b2d698366c736361ce63730d9ad8d873c701acd9a359a6b4d80dad873569b32e5078f0359ac74b936c719ccc1b4d66b06cd98d9b1cd8d8366c6b359a06e8db5839e036b1c66e361b638cd86cdac373a0d9c5b606ce366366c3698da6d86d8366c6cd86cd9b06d387368d836cd1b4cd71b4d81ad6cc3936c6b6366c01ab635a3c71ad0e5c99b8d686ba62e71ae4072e3a5a35b68c71ae51d6b618e3da3860d9ac74e6072b535a399b30d9b361b61c9b38e4732da711b63639b0e66ce1b86e360366c6cd61cad4d68e69a6e393680e66b86b538f266d06b6399ae00
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrlrlrrl part_lllllrrrlrrrrrrllrlrlrrr

theorem part_lllllrrrlrrrrrrllrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrllrlrlrl part_lllllrrrlrrrrrrllrlrlrr

theorem part_lllllrrrlrrrrrrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrllrlrll part_lllllrrrlrrrrrrllrlrlr

theorem part_lllllrrrlrrrrrrllrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738e70f1c35a4d9b1ad468d9a73878d8f1c1b4d8d69b341b3635a6ad0d9ac0d9cc7386d89b3636730e6c6d3700dc57389ab4d68d9a6d0d935b1b1b21b3371366731d8ec0d66b1cd398e67306cd356a1b4d6c366c7368036cd879c1d8e1b3689b4e36365cc6c35a69b6334364738da70d9ad0d9b846af1c4d99b31ad1b36c1cf0d71ae06acd9368e6b606ad4e6c20
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7698d39ac7361dc3b81d9b26c39b358d83b346e701ab5368e673835cc6c6ce1b8e36700db339d861b358f31c39cce1ce5875b60ece0359b1b398733394d6a39c6d38039d85a763c3c760eccda6c1e7601ce33a768635acd8d9b1875c39ac3b6877003ab4735a6d81d4ecd906d93874cd99b1b33609da6cc6e0e6ce3837361ab9c0d5db0e706ccd3c76c07653b33640ed1b61c6d36369b0db86d8366d1b61b363701d4ed8335a69ad98da1ae4e6cd81b634da371ad1b9c006eb4784f15d6c9b0e6cd8d83b46d83ab6475a736074eb400
  decide +kernel

theorem part_lllllrrrlrrrrrrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrlrrl part_lllllrrrlrrrrrrllrlrrr

theorem part_lllllrrrlrrrrrrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrllrlrl part_lllllrrrlrrrrrrllrlrr

theorem part_lllllrrrlrrrrrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrllrll part_lllllrrrlrrrrrrllrlr

theorem part_lllllrrrlrrrrrrllrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6bb1c365b4da360d6e3c4d86e3634d6c6ce61ccda741cdb0dc80d59cdb0f0cce546e38b354d6c6cd9a1d35cc1b31b874db0dd0d306b568d59cec38cce540
  decide +kernel

theorem part_lllllrrrlrrrrrrllrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x792e4e6e1b85b648d6e3866d989b6b0e6b36716a0f1b6a0e4d99cdac37060d5cae472e4e71c5b920
  decide +kernel

theorem part_lllllrrrlrrrrrrllrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x72ce5c8ba6ad873a1d8d6c3a7606ce39ad86e06e8e34dd1c6e8e03a9ae5c86e1c9e4d730dd643a6ba706e072d39721cb4e66a3719b8c74e4db1c8356c72d356a0d9cc7339872d9c39c6ce039b46c6b35a365a7338d9836c6ad680d5ad1cba3719b3074d5ad06ce1ad8d9cc3a72d9c0d731ccda7074dcc00
  decide +kernel

theorem part_lllllrrrlrrrrrrllrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x74d730dd43670d6e874d6c3740e5c9ae439c6c78e3706b635b0d9b1cd81b4d672b50db0d9b1b3986b6366b01d8e5b0e9b60db1b0f1ad874d6c39b600d99ce1b8d872d7239c7381cd8d86cd98d9cc35b1b61ad8d7301e4d6e0dd4371b0d9b61d36c374073a33371b8770ec1e8f0f47b00d5c9b8b5c46d8b93b31a76306d68d69b4cb941ccdb470d9b6383669b8d86e3639b8738039c6c6e8c6ce3a70f1b1dc3b01b58d69ad439b41b3670e66d8ec0d9b1ad86e3639c73800
  decide +kernel

theorem part_lllllrrrlrrrrrrllrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrrlrrl part_lllllrrrlrrrrrrllrrlrrr

theorem part_lllllrrrlrrrrrrllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrllrrlrl part_lllllrrrlrrrrrrllrrlrr

theorem part_lllllrrrlrrrrrrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrllrrll part_lllllrrrlrrrrrrllrrlr

theorem part_lllllrrrlrrrrrrllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6363b46e1cd6c0d99b35c8d9b90399cc6e1b8d8dc6c39c6d037466672a6b58d9acd0e9b83718d8e9ad87a1c9874e334cdc7198d99b361b5a1b89ce31d331b366399b63b03731ad670371c39e01aad669a35738ccc0
  decide +kernel

theorem part_lllllrrrlrrrrrrllrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb9b51b0cdb8e139ab5686cd5a6e32dc7106e8dd41c9b68dab95a839ba0d0d5b968da3469cba6d686e0c6d8d5a9ccd3371b183a9ab969a0dd44d939ad36716c86d6365a738dc34d9b181b6b436ad5c906cc0e5c9ce2b7191d2e7190
  decide +kernel

theorem part_lllllrrrlrrrrrrllrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8e8d34e75a1c68d6c6c69b8dc3473b0e39e87035a6c73361a9ad8e3647366c39ad0e46cd8d69ad0d9ad0da6b46b639c0dc6c6d366b0db00e9ce27391a6a6b638e4e746e1a1b3636371ac39a6d0d64d9b1c7388d6a7469b34d66c366b83640
  decide +kernel
