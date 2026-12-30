module

public import PeakReview.Proofs.MixM1.Part0019

/-! Mixed root 1, leaves 391979 through 411812 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrrlrlllrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1e3e706ece603f23d9c03d1ae62eda0738f0e9781ba4ceb58673507399b1e6cc6e6c035d86ae68bad680db2d9a26d691d99b30ead660eb58603b3875a721d99cc39c74f3877006d70db3623b3b07666d81e66d83b4cd9b00793a8f3386b5a76303758793cc1ce66b50ed8ec1e6c76006b52eb513a5a36399a73361799a6cc272e62ead98474bc4e83c71d1cc9d3c2e46acda62e4e946b566cd343d0e6746c8d9b1cd866b689ab3668b900
  decide +kernel

theorem part_llrlrllrllrrlrlllrllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f433cce61cce9d8f01d9b30e671dcc79c01b6713d8f07a780db2d9a276c760eb4079c3b390ecce61ce3a9e70ec03b275a3e306d9b13d8ec1e69b6003a71cce763a07987332e98e669b61799a7308d5c9d2f10ec6e1b38e8ec9e81b4d697620ecd8d8e6c6c1d5ad341d56cd343874cea4e536d1d866e21e6c760ed3a0ecd8d68e6c6cd81d56d340eb49d1cba93500
  decide +kernel

theorem part_llrlrllrllrrlrlllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrllrrlrlllrllrlrl part_llrlrllrllrrlrlllrllrlrr

theorem part_llrlrllrllrrlrlllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrrlrlllrllrll part_llrlrllrllrrlrlllrllrlr

theorem part_llrlrllrllrrlrlllrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d38f3872c39b1b64d8371e63a1ec34e6c0da669acba4e972361b34d4d9b1b340d9bab641bc3cc86ba8d75a41b37660dd86bab5a60366e1b3cc81ab599a1d9b0ed0d5acc0e6d64731f437388db26e90746bada23ab98ba90d670de879c46da6e172da21aeb523d4a0e8738ee19e30d9e70e8ee183955b8b394d0d69ac6cd9a10
  decide +kernel

theorem part_llrlrllrllrrlrlllrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x73e707b380f3e700e73398ee81e3a5c1d33b619b07666cc3671ec76039b33c63b680dae626e91d9d83b43b6180f387668799b0e674ec701bc3e387c703734d89ec760ecda01b8f3876720e731b5d0f63c1ec7801d4bd44e8d8d99cd1766c26b62eb6611b4c35c6732c6b68b394755b34d0cf18db1e16e26b68b00e7b81b8e9c1cf90f99b06e06cce36c35b934397874bc1b3386ce6a6e40739c5da76035d86b98bb580dad927a4759b30ed43b460ecce61ce3a770ec073671769b9806e66c4dad88f3361da66cc1d66cc3b500d99d33472b339c5c9ca74a80
  decide +kernel

theorem part_llrlrllrllrrlrlllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrrlrlllrllrrl part_llrlrllrllrrlrlllrllrrr

theorem part_llrlrllrllrrlrlllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrrlrlllrllrl part_llrlrllrllrrlrlllrllrr

theorem part_llrlrllrllrrlrlllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrlrlllrlll part_llrlrllrllrrlrlllrllr

theorem part_llrlrllrllrrlrlllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7ce3c6c39e1f383700de6c6d37078e371b403ce70f3c079e83b839ce31ce1b361cd639b0e6701e71ce1b8f1c0dc78f073e61e06e3b0dac39c6e1ad9a00ee3dc78383c7ce1d9c01bec38dc6e0e7b06e36807ce1dc0f1c7638e7330e7470dc73878b903e3c7839e3c06e783cf40e6c7386cd9b073639b0dc9c6cd800e6c6cd8738d9b06763a3a8db1b61ad9a0c733663671b360b573345c86ccd662d6c9635b1687b0e371b83e707c1b8dc0d6a4d66b1b61b366c1cd71783749d8c3749c6cd81d48d9b1b361cd8dc6c19b4e36371749cb91b4e0b990d69a9cb4d919d334e969b4730b1b3568b56cc5c80
  decide +kernel

theorem part_llrlrllrllrrlrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrllrllrrlrlllrll part_llrlrllrllrrlrlllrlr

theorem part_llrlrllrllrrlrlllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad2d9b13a97a88f498d5b3631b3362eb11ad6939720bb167a51aa74ba3b2d8b435984da71b1ad8bab6613a5e88e985af4a988d9b1b346cd8d9b05aad69a89ad34d9b1ac2ea4365d3345d27529aad9a68ae50e71b2b61b365c8763b836d06b661b38db2b435c750e673987336c0e86cd8bccd84d9b1765ccd08e9789b43667474f06cd8bcd8d8e6c186b4ba4d6c5d6883a36cd8ba4e94746cd996b26cd8ba436cae9411b3636730d730d6ab2399b34761366c6cd1b363c66c16b3369ac21b4d68d8db46d82ea674c4e666cb4d68d85ae48d9b1ab46cd8d9ac16ab66689aad9a6a2c0
  decide +kernel

theorem part_llrlrllrllrrlrlllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f84ece0f9c39d90e731d4f1d03a71ce607b1b59c1b6874e3707b1c3cc39d691ce0f663b003b9361f1b1798878b9d6878dc1b368763c36c1ad9b0ec0d69cd8d72369ad0e6c6b68399cc6cd874ce66c00
  decide +kernel

theorem part_llrlrllrllrrlrlllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7cc761ce39cc1b8e683b8ecce1d67036b1d9c6b60ece039d3a1b3cc7600f17670d790ecce61ce3d8f00e6ae86d7313d3b0780f31d1e66c3973c701ce6359ccbcc01b8e6e60f30d5b3626cce68bb3611ad69368735ad0e665d30da9b2e41d9a9b6683b43ab6618f499ccb50f63879879a9b5a0ec1d938f52600f16ec36ccc366d690e71b83b4706ce366b2d1b35a1cd8da1b363668d9d301b9c39a73c43c73436cd89b2d1ba4c6d99d0d5a36b49cb41ad8d9b0d9b3603b271b3760758d8d9e07339e06b4b93534d65a72e86b4c1cb669a9ccd8d9a00
  decide +kernel

theorem part_llrlrllrllrrlrlllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrrlrlllrrlrl part_llrlrllrllrrlrlllrrlrr

theorem part_llrlrllrllrrlrlllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrlrlllrrll part_llrlrllrllrrlrlllrrlr

theorem part_llrlrllrllrrlrlllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1fd070f8f9c3b3700fcc79c00f27c6e1cd39a1e3673407b8760e5b8f31c3972371d38734e403eec0f07c63e398f079ce1d89b8e4039c78f06e3c781acd96a1ce718e6c37271b0e6b1cd86cb6b260d5b31c1f0e371b0f47c1e3703a939b1ace1b366873658e6c399b3607486ce68e64d9cd1ce23a4dad26d1b1b66c4da3727058e669a9cd34d919ccd3969d1b0b073c7837c0e65cc9ce2f2710e747399872da91d8e7437886d3a3635a5d89d2f446d30d0e7b078dc1ce3c781b3399b09cd8e6cb0dac9ba46cd839cc73561b536b6236c0d5d334740d9b1ce2736391ab99a26d6368da6d0e6d86da0ba91cd39a39939a7347388e9365a74b46d31b6367168d69ad0580
  decide +kernel

theorem part_llrlrllrllrrlrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrllrllrrlrlllrrl part_llrlrllrllrrlrlllrrr

theorem part_llrlrllrllrrlrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrllrllrrlrlllrl part_llrlrllrllrrlrlllrr

theorem part_llrlrllrllrrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrllrllrrlrllll part_llrlrllrllrrlrlllr

theorem part_llrlrllrllrrlrllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x770f0d96ccc366c69b8d8d4636c798751b33366c708e719ce316b529b33998b43c71b36339b186e36364f1b873235a91e70ee0d99b330d9b1b1b3635861ce34e71a35a3666d38d858e719ce345ad92c0d6c8ea5d269aad698ad1a9b337499a2d7a54c4d6c9748d9a6a6cd8d9a17549ab598a3a56754a84
  decide +kernel

theorem part_llrlrllrllrrlrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x79c6c78e3683c786ce6878f0d9b41b2e99a239736339c61e370d68f1b872d0ea439cc73986cd61ce3639c730b4738d8e71b0d68d99d33450f3c368e786c1cf0d9b0f1cd836c9ba46c7536b6239c11f1c6a78f0d90f1e1cb91e3c369c86ccdd266886d8db0e59cb0e71ce1d8e705ab662371b1b8d86cd587368d8e747382e903a5666b562d353436a6e91b1cdac8e616b3d28d35c7651ab09b336b49d1b0b5e95311b668dad83a8d744d9a9cd685d21ab64ba4e94d56d315d286d8e70f470d6c8d9c6ce1acd4733670d9ac1d436cd89b4731b99d0da39b41d1b595d28e35ab35c51d423b1d1ab2d69a9a878e26d68db43aa3710e6676385cba626cb99a2e91b34e68b5a4d56d3141ad0
  decide +kernel

theorem part_llrlrllrllrrlrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrrlrllrll part_llrlrllrllrrlrllrlr

theorem part_llrlrllrllrrlrllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b35998
  decide +kernel

theorem part_llrlrllrllrrlrllrrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cf60f66c1b8371f383767300d9c6e1b6687359b318d99c366cd80ecce61ce3d3c073597681b5a4e8ecd87a1da307670e5f1c0ecd986ce3d3b00db389b5b11e760ecda0ecdb07a01b2e99a3955ab394e540f871b8dc87b83e0dc73581d38e371d1d41ccf0e36c366d4d43d1ad2ed81ce3c386ced19b03a9d40f38738c7361ccd9cc1e70d63ce1ce30e791b3606ad98d5ac86bb88d7a43598dc751aee21af48e583a39ac6d9a11b336c9c6c2d6669af48e8d84d9b1b346cd8f19b071aad69a20
  decide +kernel

theorem part_llrlrllrllrrlrllrrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x78e371b43d1f06e3703671c6e363a839c6cce1b366873760e5c70d9da336074e83671b361cd8dc9b06ce986d9a3a8db1d86d5a0c39c6e1ad9a1ce718e70d9ccd81d26acd35e46b1b0b55b3446b52d6a4d669b34d45a0
  decide +kernel

theorem part_llrlrllrllrrlrllrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrllrllrrlrllrrllrl part_llrlrllrllrrlrllrrllrr

theorem part_llrlrllrllrrlrllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrllrllrrlrllrrlll part_llrlrllrllrrlrllrrllr

theorem part_llrlrllrllrrlrllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1bccd9c39b1b36039cb66c733980ece6367381ce39c3c78e0d999b36381da6b60e66ce1ce39b06ad980de71b361ce371b01e4ece3670e6c6cd80771ce1ce7039e8f06e7ce01b8d8ea399b86b680ece639c7381ce39b0e71e383999b38e80359b345b49d2c6ac73398e71b360b674cc4d66cd174a35b166a0
  decide +kernel

theorem part_llrlrllrllrrlrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrlrllrrll part_llrlrllrllrrlrllrrlr

theorem part_llrlrllrllrrlrllrrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad4ad3a953536672d693a3616ad5989ab662e91ad33669a8ba4ea9474acd50
  decide +kernel

theorem part_llrlrllrllrrlrllrrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e2f3871d9b0f1c7981cd8d66b2c1d38f3870e6c7360371ce6c1e706d935ad88ecd339b1876a1d5acc30db27a47a3360d9b591e670eb383b34ce6c61da81b4d6b48ecd8787a300de8f9c07bc81e6c3671d839b398c3a7631b60f339873c3ce0766c399b1dc073335b1783d276301e4e8ece1cbcc0e6e86d993d8f07700dc798e87398e9e3cc03a5ae49d1b1b2d8b99b135a975a88f4986cd8dc568eb5866c732cdc5803d87339a1e39a1b66c4dad88e98db2e86d9b11b64dd20e6cd1b5b01b8d8db546cd836cd83969a69ab4d68d86cd34d9b1ad01b8f31c39a7360dc6e1ce4e683a669ad6c4da361b34d4d6c6cd03671ad86f41bc386cd8b4d790766c374366eb40d96b46c6cea06ad98768f0d6a80
  decide +kernel

theorem part_llrlrllrllrrlrllrrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x79f303e0ed8738e878d9b187333636c1d9c3998ed8738ec0e6cb1ce3360371e70e1cd8e6ae81e4e70e71cd81ba4cd3596cd89d4bd11b0d9b1aad1d8cd8d9a0371f38376c078f9c1ece01b71370db343b1b3631b86d8db01d9b0e71e60f361b363b036b49e9d83c1bb460f386ba1d9cc39c79c07399760dae49e9d83c0356cc6ab669a80dc6e1cd39a1e370e69cd07334dad2746c369a9cd681b66c4da36b274375a1b61b536835b1ccd86cd9cc0d5b26d5079c358ec738c39b1b60dc79c3998734f26c0d5b31ad50d9b169af21d2d31b3633635d435b1789ac19b58eb420
  decide +kernel

theorem part_llrlrllrllrrlrllrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrllrllrrlrllrrrlrl part_llrlrllrllrrlrllrrrlrr

theorem part_llrlrllrllrrlrllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrllrllrrlrllrrrll part_llrlrllrllrrlrllrrrlr

theorem part_llrlrllrllrrlrllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1f8f870e7b0f80379c6cd8738e6c03dc3b81dc3c371b51ccd1b8ec70e69a079ce1b9c0dcf81e706e4d8e39b8c6c6b00ef98f380f79c01f38f86c3c7b83e007c7835b8dc39a723c6e1cd39a03e70f381dc3b83b1ac737186b47638e7330e5a00e71b361ce39b0746cd8e371b86d609ccd8e71b382d99b3311b34cd9b18ba5356cc58738f1b0e7c1e3c0d6c39c6e1ada1cd9c639b0e66c18e71b361ce366c19b8e8e8e71b86d682366c69cd363645b2e668a6cccd998b5a940
  decide +kernel

theorem part_llrlrllrllrrlrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrllrllrrlrllrrrl part_llrlrllrllrrlrllrrrr

theorem part_llrlrllrllrrlrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrrlrllrrl part_llrlrllrllrrlrllrrr

theorem part_llrlrllrllrrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrllrllrrlrllrl part_llrlrllrllrrlrllrr

theorem part_llrlrllrllrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrllrllrrlrlll part_llrlrllrllrrlrllr

theorem part_llrlrllrllrrlrlrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1f2371f387839c73b0dc3903e4e0f8dc39c63c721cce371d8d86d8da1b6373606d9b0ec079c3c369cd1cdb23686d368e71b03e1cdc1cf076386d8d968da743b1b1ae8de06d368366c73361ad8e71cc01adc6730e66cd87361b8d70d6366b86cd0371ce1cdc1ccd39c6c1b8d9b0d9b360e6c7366c0ea66d9a3a03a66cd8d9b1366c6cd8872d9b1aa6b635a41da3b0e6731b349b398d9b10ec786b2d9a6a01f1c9c3e370bb10e5e368e786c39e306e4e36c763706d8da1d36373606ce673836cd803ac78b71cd86cd81b8e39c6c76370366d86e1b66c3ac36c6da01d9b26c3b3538399b36366c4d9b1b2d9072d9b1ac9ad8d5a800
  decide +kernel

theorem part_llrlrllrllrrlrlrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7e47dc3b01b9738dc4e786e20ddc3b0e747389ce39c407e4379a7306e5ce39c4f1c6e200
  decide +kernel

theorem part_llrlrllrllrrlrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrllrllrrlrlrllll part_llrlrllrllrrlrlrlllr

theorem part_llrlrllrllrrlrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1dbcce66c07e40f99c3bc785c839d31cbc71e384f1738d9b0d9b07b361d00f1cf89d00
  decide +kernel

theorem part_llrlrllrllrrlrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrllrllrrlrlrlll part_llrlrllrllrrlrlrllr

theorem part_llrlrllrllrrlrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ef368f018ff218ddce1e700df8781e2e69adae1873720dc786cd9c3666cb5a4d8366f0c72e6c9b003f21793d8f078b69bb18736800
  decide +kernel

theorem part_llrlrllrllrrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrllrllrrlrlrll part_llrlrllrllrrlrlrlr

theorem part_llrlrllrllrrlrlrrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1dc3c371b4738d878da39c7039c9cf0d86ce61b6365a369d0db1cd86d36835b1ccd86cd9cc039e3c1b9e0734e6c399b360e69cc73c8d9b01ec370d9b43d1e1e36c0db361da0e5a66c6cb4e9788d86cd358d9b1b3403c71b86ccd98738d9b0dc6b8367386cdc0d99b35341ce398e71ce0d5b2366cd87586cd9cc36cd06b906d6c3b0e71cc6cd273398d9b10ed1d86b2d9a6836cd86d9b06cd35399b1aa1b5a3b43a80
  decide +kernel

theorem part_llrlrllrllrrlrlrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b9e0f3c0e69cd1ccd6c1b4e68e746d039c6c736c8d6c1b4e4e6d46c1cb4cd8da72d1b0d9a6a6cd8d9a039c78da1b8f1d06d8db0d6b439b1b61b36681b6370da72c36c76361b6370365b343b1e1aad6680dc6c6e3706b51b38d70d98e71b386e35835a8733639c6c33ac66d9a3a11cd9b0db360d669a9ccd8d6436b46d68750d9b347366c1ab591cb6a20
  decide +kernel

theorem part_llrlrllrllrrlrlrrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrlrlrrlllll part_llrlrllrllrrlrlrrllllr

theorem part_llrlrllrllrrlrlrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1bb68ec0ddc6e31b8dc40f39c3ce06d38e78736c1cf0e781d8f01cb71cb91b8e720e7386dc1cc78db0da6d0f1b61b636836cd875b003799b4e07b8783973c3c390f39a37381b4e3c7878db073c39b81d8ec00
  decide +kernel

theorem part_llrlrllrllrrlrlrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrrlrlrrllll part_llrlrllrllrrlrlrrlllr

theorem part_llrlrllrllrrlrlrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1cbee1d81f39c39e3806f38770736364e747320f8f073c78373c0d99a6cd3501f63c0f73c1dc03763c3c71ce278e39c41e70f3879c1b4d8d939b473200
  decide +kernel

theorem part_llrlrllrllrrlrlrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrllrllrrlrlrrlll part_llrlrllrllrrlrlrrllr

theorem part_llrlrllrllrrlrlrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e7e381bce368dc730378e3c787389cf0dc4073e731c1bcf0d7239c6d003e47b870f3872e71e1a07c1f1e1b391e366d0399c78db0e6d0dc6d83ad8740ee1c78dc39c63c6e1cb907368ec639c8db1b46d31b636c369b41b366c39b3600f1c9cc78db0e70dcd8738273366c39b0d9ac6b1b3670d9a0ed63ad01cd8e7139c7388da6d1cc6d8da39d0738399b361b8d707339c366ce06accd66a68738d56cd403cd8f07c5a1f1e1cb91e3720e671b8db0dc6d0dc6db036cd87601cbc71e13c5b39b0e6c1ed1c0e727346d8db0e743c6d873839873366c39b0dc6b1ac6cd9c36683b35a36cd000
  decide +kernel

theorem part_llrlrllrllrrlrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrllrllrrlrlrrll part_llrlrllrllrrlrlrrlr

theorem part_llrlrllrllrrlrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f97e83c072f1c3e3c6d0f1b07c38d9af11cd36c9b0739a39c6bc60078b7b19ce723c73003ba17f0e0fe3639e00ec7dc3e00f2dc73873c701cbb8761f0e36783d1f06cdc01e6d1e60e786b61bd0d686cd70d69cc399b1ad3700ec78738d6c371ad073639c39c6ce0d578b4c6cd366c01f9c3e03e38de874d878e7403d8e1b8e68e73439731cec4d86e636c6c072e6b46da0f9871b361ce35b06b35d435a7930e66b878b4e74000
  decide +kernel

theorem part_llrlrllrllrrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrllrllrrlrlrrl part_llrlrllrllrrlrlrrr

theorem part_llrlrllrllrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrllrllrrlrlrl part_llrlrllrllrrlrlrr

theorem part_llrlrllrllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllrrlrll part_llrlrllrllrrlrlr

theorem part_llrlrllrllrrlrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7bcd8d8e71b03e387999b33603b1d8f0d6c1d6c371ce1ce70740de71b1ce360763b38d8e71b01d3c71acd60f3361ce70db835b0037ce86b56b06e9e11ce71cc6e39c136b4e66c21e9c3b339983c78e3a0eb51b8e70e73835a1b9c731ce39c100f8e70e7383ad1b8e70d9b831cd9b1b3611b66738d84dad921e639b87386b60ead86cd8d9b0e836e36371b826d9a6cd8406cd8e7cc1ee3703d9a6e3601ce3e707b8d8e6e006d9b13748d9a36b3626d9b11b5a4da00
  decide +kernel

theorem part_llrlrllrllrrlrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f9c3ad43c639cd8e73826d66cd10ec76669cd8d81e9e0ead66075b0db8770743d1b398d9ce080e5b789b1b6a4d8770e5d0de88db34e67309b6b100d9ce39f380e71cf980db2e6689ba91ad1b9c6c6e3984db2d9a237526c06cd8e7b81eae43873e703e69ce07ab6406b33749a6b00
  decide +kernel

theorem part_llrlrllrllrrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrllrllrrlrrll part_llrlrllrllrrlrrlr

theorem part_llrlrllrllrrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrllrllrrlrrl part_llrlrllrllrrlrrr

theorem part_llrlrllrllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrrlrl part_llrlrllrllrrlrr

theorem part_llrlrllrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrll part_llrlrllrllrrlr

theorem part_llrlrllrllrrrllllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e70e3786c3c71e706db3683780d99a6ccd60db61ad98b61b87a4dc58da1ce35a6b60e66ce1ce371c1e836d86b662dc0e96ad989d3b0e8dd11e9371606b530
  decide +kernel

theorem part_llrlrllrllrrrlllllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d9cc73367039c6cd879c38db86c1ce3a371c7580f1b4d6c1cce70e71b3836733039c6ce1ce366c1cccec71d41b9334d6e26e1d30b6a6d938706cd8e66cc35b0d5b316e20f38d9b0f3871b8d81e70f3837706dc0e5e7073b4d6c0e6db00dd86e1d8e878d7383760dccd91d806e6731ccd9c0e71b361e70e36e1b81e38e8ec761d980738dd86d0f3871bcd836d80dc761d9a1b8ec36d36036cd8c6bc874bd13875ac39b1b61d6c0dc74bc0e66e179c31ad62eb6206b661b2d39c6e1b24d96c9b1ce39b0e71b0d039c6e361ce36c6e07333b1c7506ce3635e46e1cc3a36a6b6661d00da9a69ad4b5733136d45c8da366a0
  decide +kernel
