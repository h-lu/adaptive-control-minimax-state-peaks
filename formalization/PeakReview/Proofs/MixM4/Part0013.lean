module

public import PeakReview.Proofs.MixM4.Part0012

/-! Mixed root 4, leaves 254832 through 273815 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrrrrlrllrrrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x78cb66e135a5b626cb4d3669ce1a1b34e9a1b523a7474e866e4e63a74e46b98dcc0d9b1b4da7406d8b6c8d99ad8726ccd9b0e435c7272b661d3936635b1d1b30359e4bc91ad6935a9b66180d5a9accd9ac61ad686ad9989ad39c66c8d99ad70db03596ccd9346b2d9a6cd1b00
  decide +kernel

theorem part_lllllrrrrrrlrllrrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lllllrrrrrrlrllrrrl part_lllllrrrrrrlrllrrrr

theorem part_lllllrrrrrrlrllrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrrrrlrllrrl part_lllllrrrrrrlrllrrr

theorem part_lllllrrrrrrlrllr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrrrrlrllrl part_lllllrrrrrrlrllrr

theorem part_lllllrrrrrrlrll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrrrrlrlll part_lllllrrrrrrlrllr

theorem part_lllllrrrrrrlrlr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b539b88d63785d273974374346b98b5b31ce0e6d61b39ad073d01d38d39c7380e566e366c36c353b1683a9d64ea13725a74cdcc3b1b366b06f035c6eb0e0dc6e1b07334cd998d99ad39c1ad366c1ad38dae07339d06cd69b0d69acd60d671b66839738074bad929d439ab3665b9c306d680
  decide +kernel

theorem part_lllllrrrrrrlrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lllllrrrrrrlrll part_lllllrrrrrrlrlr

theorem part_lllllrrrrrrlrrllll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cbb1d8763c1b0d9738e74360d9ce1d86cdc3a1b1e593cbb123b169b1cd636d8364e6c761b21b938d6db06e35b0d9b606e36747600ea7646ae65a365e8ec3b8783603ca7538db316e50736b036764f21d86ce750ec06b8dc6363a6d1e4d738c1d53572ad43675381b38dd1d00
  decide +kernel

theorem part_lllllrrrrrrlrrlllr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x72ec4b74732ecdc36c1d341b3c9dd89075365736362dc90dd5072ec4395d9356e334369d4e8390f326b2d6c761b06de4e48794f2972d9c3395ca0dba50754dad0db541e38f1c3c707670d78398eb5c73076c3b036cd86d8ec1d3b303c9b91736c6c738dd03c9c87371c39c6e83c9c8e9b3639b0d6d3681db1b0e6736c00e5b385ae49b8dc39b83366e1b861b8e39c6e0e4d9c6e3707235c6cd86e35b069ce358dc6d83072b719728dc97927370dc339b86e10395a9b634cdc646cda3364e672e471ad68c1b2d9b86b1ad0dc65a9ce36c6d836633673872603cc9b2dc91ce65f1c3c70e60797264e572c5b36366e0cd9839d2d7316c81d53572d0e6ab7196a00
  decide +kernel

theorem part_lllllrrrrrrlrrlll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lllllrrrrrrlrrllll part_lllllrrrrrrlrrlllr

theorem part_lllllrrrrrrlrrllr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6bc5db60f035d8f219b3b63a1ce3dd1ba0703d380
  decide +kernel

theorem part_lllllrrrrrrlrrll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrrrrlrrlll part_lllllrrrrrrlrrllr

theorem part_lllllrrrrrrlrrlrlll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b64d5acd60ea6da0e4e9d86b96636b9606cd83c65cf430d96e319ad370e666e381b33713669b1ad9c0d96d38d1b3366c6e01cb3399a35b26cce6681d8d5b8c74272cce69b1b8e1b0d672c72e760d70d9b873c1cd8f00e6c69ce3c1b1ae63667360e5c87339c6c366e3836d86c6e36c3c706ec370d9b1cdc00d6b26b4d9e199b8cc1ab6535a74e339c601d2d724e5b28d3972e2758b9c6791874e80e969b361ce337186cd69b60e8d6b44d9d8e1b5a1acd972c36cc0d56cb934d86ae65987326ae5963656e33718d360e9c74e00
  decide +kernel

theorem part_lllllrrrrrrlrrlrllr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cec8ec75a6c0d9b0e71a3b1d87638399733986b61b36c36369c74f039b8738371c6e386b71c06caf19359b31ccf1836c69a72e46da3c391b36c36399d36c0e5cdb0d806cd7269b383b1ab64e81ad68d69ab50e61d4ec8d5b8e2e51b2e761e87370f072ec40d9d4f62e483a9ab5686e03a746c6ba34738e70733674e1b38366d3b036b4d86cd9a0d5b4cb51d1ad2e6666e326c1d4e3a703a6bc61be4875335cab50d75300
  decide +kernel

theorem part_lllllrrrrrrlrrlrll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lllllrrrrrrlrrlrlll part_lllllrrrrrrlrrlrllr

theorem part_lllllrrrrrrlrrlrlrlll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1db30d6c7983a76660e7518dcc6cc6ce366d81e364dc781d366c6ce1b68d9b603b1cd8d6c36d1cda01cd99b1ad983a6d361ccdb1b40ead9b1b36072d9b0d6b636c00d9b873866ccd9b0c6cd8d9b0d9ad839366c6cd86cdb0721b8d9c371b836639b1b1ce39c1b30d99a6cd8d9b06cd86cd8d98d9b1b36836701b8cba4dc6c5b8e239b86e16b71c26d6366d0e70d366cd61b6180db1a67326cda6d0dc70db0d9ce1c9c1b636c357239c6ad0d9ac6cd86d8ce35ad1c1b36366c3966d301b370d8d98da71ad8d9b06e38d8738e9b60e58367387266cd8d31b6368d9b1b360e6d1b0d9b0e71b636c1b8e1b00
  decide +kernel

theorem part_lllllrrrrrrlrrlrlrllr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d3b30e339cccd68753670d9b360765b2396ce34db61cd806b4e8ed90366c6cd86cd8726e39c3c6e0e46ce36366c6e0d98d9b1b386cd8d9b06e381b2d9364db1a6e39c1b8c36c9acc6b66c6cdc0e6c6c0732b71c4d9d199cdac3630e7199ce4d8d340db1b61cad474e8d5a86cd5a8d9ab50d6c6746d8b8366c6cd61b4b36c5c06d8cd4e71ad8366ad46c74c9b36366c35b271ab65806b4d6366c6c36c66c9b2d61ce35b1ad83719b0359a674cd93663580
  decide +kernel

theorem part_lllllrrrrrrlrrlrlrll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_lllllrrrrrrlrrlrlrlll part_lllllrrrrrrlrrlrlrllr

theorem part_lllllrrrrrrlrrlrlrlr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ba3743d1ba0e66e8369b4da1ada4e669ccd606d3a6b40e9749b6362e71b8474bb1366666cd8e70c1b5a36a0d5a9b4ccd9986ad3599b36306ccd9b1ac356b303a6c731cf30ecc6b81ce3670ec6d8e81ae2f16cd9c1ae0e5b1ad1d39367383c726cdc01d2e8d6cc5b923b385b6646ccd9b0d365b361a0dad1acf25d206ace56a35a6ce336435ccd1ab3665a80
  decide +kernel

theorem part_lllllrrrrrrlrrlrlrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrrrrlrrlrlrll part_lllllrrrrrrlrrlrlrlr

theorem part_lllllrrrrrrlrrlrlrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad99a359b34d836b1cc6cd98da0ea6b586d3a70367386c6d8d1b4e366c6b60dc71cd8399b636872e06ce70e58db1b0da6c6cd8d9b06e38d9ce81ce36c6d8371c6d80738d68d9c35b1ad8738e706d368d9cc0d6b938e91ad9839c6ce1b35c1b3635b0da6d1b60db1b61ce366c074b3635c9b1b361ad38d806ccd367386c6e30dc69b1b39c3970db1b035b8ec31b53a1ce339c6cdb06cd740d74b3600
  decide +kernel

theorem part_lllllrrrrrrlrrlrlrrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b70e5738d9b0e436b61b475c760ecc6b60372b46e5e26c1ab4d973237271d8e71b0dc73803572b51cb9371c5b8e21b36b03c9d1ccbc9b387306cea790753974b90dd039b38d8d9b81d9ae1b36075b8d9836b369b3601db343ad9b03a7666073366e0e786e0d9c6b8738f035b363661b4d9b0db06cdd1ad8366d86e036b6346e370e706cdc6c371b87381d4d9b1b361b6360eccd1b36366c366b6006ccb664dc6c5b8e239b1b16d8d89b4d9c36c2d9b61b860d69ab46ad4d996ca07663670e63ad8e6371b81d9c7700ecd8ec1d9c35c1d6cd8e60eb371ad8035b16ec39b8783661b8d371b8e0d9b0d74d61b8db0d9b81d9b0dc6e1cdc00e5726ce2d991ce362dc9366d86e19cd8d886b5a3569cae500
  decide +kernel

theorem part_lllllrrrrrrlrrlrlrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrrrrlrrlrlrrl part_lllllrrrrrrlrrlrlrrr

theorem part_lllllrrrrrrlrrlrlr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lllllrrrrrrlrrlrlrl part_lllllrrrrrrlrrlrlrr

theorem part_lllllrrrrrrlrrlrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lllllrrrrrrlrrlrll part_lllllrrrrrrlrrlrlr

theorem part_lllllrrrrrrlrrlrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccce71c35f1c4d8f68e86c1b6d81aec6c78e1ee86e0eec06d6c6e0dad8f01d8ecd83cc79c0e6d61cdad00fb1363b1727b44f6880397989b3d31cea06cb6ace644d9bc59ce363781b3674c6e03a9d67339800
  decide +kernel

theorem part_lllllrrrrrrlrrlr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrrrrlrrlrl part_lllllrrrrrrlrrlrr

theorem part_lllllrrrrrrlrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrrrrlrrll part_lllllrrrrrrlrrlr

theorem part_lllllrrrrrrlrrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8d3768f0371e0e5d26c6cdb236738366e1ae0e5d886b3746b91c87334d98d8dc7318d5b8d86cd8768e86d639cba0e46d8e8e61d935ad0dd50e9ba706e0e71b806ec5c9b0dad343b32ec4d6876680d669d93a3665ce39c39c3660d9d93a80
  decide +kernel

theorem part_lllllrrrrrrlrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lllllrrrrrrlrrl part_lllllrrrrrrlrrr

theorem part_lllllrrrrrrlr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrrrlrl part_lllllrrrrrrlrr

theorem part_lllllrrrrrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lllllrrrrrrll part_lllllrrrrrrlr

theorem part_lllllrrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73c3d870e636e4d87d380e5a6c6cd8e91acd39c738359ae4d681b963aba40fc4e4da1d93665ce39c360dd9037b0736e701b9c3e0e36cd83c9e46e1ada9b01b397387670e3f07c0359ea2e9c7261b366ce403c9ad9ac359ad3583a70ea91f28e6c974e374366c399c6e381d98f38c3a6b4d86d36d46cda1cd807716939ad3a01b698ce6b3344fb0f83ada1ec0f1ea06ce4d66cc35b5b81ba4da0d8d6b1d9b18f25c9ae9070e5b26b46e8e3986dca6d41b334e71c74c3b30de2b4e95a800d5a96b723635ce31c353b279c7386c1c6f0e074d36a6d3c369a6f0e074dcea3341a6acecc356c8c0
  decide +kernel

theorem part_lllllrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrrrrl part_lllllrrrrrrr

theorem part_lllllrrrrr : start.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrrrl part_lllllrrrrrr

theorem part_lllllrrrr : start.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrrl part_lllllrrrrr

theorem part_lllllrrr : start.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrl part_lllllrrrr

theorem part_lllllrr : start.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrl part_lllllrrr

theorem part_lllllr : start.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r (by decide +kernel) part_lllllrl part_lllllrr

theorem part_lllll : start.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l (by decide +kernel) part_llllll part_lllllr

theorem part_llllr : start.l.l.l.l.r.ok := by
  apply Work.checked _ 0x76a3c356d673b52339d1875a0f9c65cca1f2e40d1b9c668dcb932d43732dd11b9656b9283646b7268da69bcb928d03b2c761aad598e956b65a4ecd36c30d5ad2da60d8e966b1ab9433eb097a51c9d58b2d59395cd8cc6180f2c797921ce572e46ccba69366696db1ce0d881e0de4d6c9ad0e5a6b41d89cb4d6bc784d9a6cd19d69c38eb61c39cc035af193c786699b66c33980f1b80
  decide +kernel

theorem part_llll : start.l.l.l.l.ok :=
  Work.join start.l.l.l.l (by decide +kernel) part_lllll part_llllr

theorem part_lllrll : start.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b5b1b361ec13b15e9f143a72ae71943b08
  decide +kernel

theorem part_lllrlrl : start.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1bf8a1e17738f0b9c753d043f15e3c208dea2e4b6b4b6545d5ab522437c51bcb920bad1d94d9b6a6d451df48ead50f0b69b61b4da36c6d8105acd968e738075536aa5b97256cd8ac25ad368b941d68e9de2be3c143c2d9b5b076e0739c20e9b955e2a8b92dac6d616d8db0d1ca81fcbc4e5a0bd5122f448
  decide +kernel

theorem part_lllrlrrlll : start.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7e9b94bb38741eb208f19c78ecd27c7a8e1e8e847b27640be4774371b18e63ad4d6b0769b03cb3946b4d95b0d9ab60e73681d8756a6ad90ed3680e5c996d368e53961d39730e9d0dad1b0e63668d69b33661ad4da3c1ad4da8d9c40767600ffa2e45e75823fd120e9d47a2e4b69c69ca355b63c39341ea75020eda38a73a8f0f470ae559aac6cd8b3536715a1b4e559cab05ad8e887da2a0
  decide +kernel

theorem part_lllrlrrllrll : start.l.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1aaed158da6b34d9572a19769c29aacd99728dad19a5b8ca6ad9a6d8362d6ce1d10e6d50b69cab369c5a1e10
  decide +kernel

theorem part_lllrlrrllrlrlll : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b366c36c32db1c5356ccc6b545b4e28d69ab46cb4d9c5a1b3635a72b41cd68db419ad3568e6b4349acccd69a63599a6b34d42d5a9ad46439569b4e2d1b35b0db0f12dc714d56b3351ad585b4e282
  decide +kernel

theorem part_lllrlrrllrlrllrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllrlrrllrlrllrrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b366c36c3c4b6c714d96cd8d6c1ad916b64da2395a72b46d8d8b59366cd87616ce21ad8e569ab41ad8d59d6c3c2d439ad81c9b3635a72b50d9b360e6b61e09cad4d8d9b0d5b31b516ce26b1ce2d358366c6b61cad4d8d66b0393669ad1b38b94d8d66c1b2d9a6b410
  decide +kernel

theorem part_lllrlrrllrlrllrrrll : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3366365b30ccd6a6b458db19c8d9a6cd1b33668671b3366356cc331b5a33c60d5b31b516ce26b1acd86ccd9a3666cc3371b139968d66c0d5a6d0da6c57329ad1ad4d68b366c535686ce2e536358d9b16cd89b1b341a8
  decide +kernel

theorem part_lllrlrrllrlrllrrrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b35a366c6cd8366cd683936b1c735b0f068d9b1acd86cd8e66c1c9b358db0c3996a6c6cd86cd8b67136359b06cd8d9b0e65a9b1ad3581b361acd8d5a6c359acd8366c6cd86b6366c0c6b4d8d69b0d9c6c6cd8d8366c359b2c6b4d6b060db1b16b26cd9b0db0b6711b35a366c6b358366cd6c0cdac71cd6c3c18e66c6ce361b36399b069b35a8db430366b1b6368dc366c6d81ace5a3785a6e9b342f10366c399c96b26d8d8b6711b36368d66cd1b5a0cd99b384d9ac6cd866d36886b4e65a8e67896c9b6362d9c41ad8d66c35b1acf1681b30
  decide +kernel

theorem part_lllrlrrllrlrllrrrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lllrlrrllrlrllrrrll part_lllrlrrllrlrllrrrlr

theorem part_lllrlrrllrlrllrrrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72b4e56a36c6c5ac9b366c36c2d9c4366c72b4e56839ad8735b039366c6b4e65a86cd9b07a3c18e55a9cb46ad98da8b369c5371686cd8e8e5729b1ad0749b34b995a9ad0d65b3638390
  decide +kernel

theorem part_lllrlrrllrlrllrrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lllrlrrllrlrllrrrl part_lllrlrrllrlrllrrrr

theorem part_lllrlrrllrlrllrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lllrlrrllrlrllrrl part_lllrlrrllrlrllrrr

theorem part_lllrlrrllrlrllr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lllrlrrllrlrllrl part_lllrlrrllrlrllrr

theorem part_lllrlrrllrlrll : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lllrlrrllrlrlll part_lllrlrrllrlrllr

theorem part_lllrlrrllrlrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x736a370b536716359ab1ad3671686d366b06da3c19b4d5ac36d0d23572d1cb3725c86cd6b4174d72d0dd609b35ad0dc2f4711add1c2dc9371b35b06dc16ccf188dc71b58d674e2d0e6d605cb9b586e09ab6359ab435a6c6d8f0b535b1b619ce20e6b61b3959ccb50339b1b86b6359ad0e6b581835a6ce2d1b71c2f24dc6d6c1b705cbd188366b1cb4e73685c86b6359cdb0f0b50335a6cb46e4b9366735a3c16e486b58d69b4b41d35ac36d8183959a9b638ae546e362e536658d6b1ad367168736c1cd6c3c1736b0dc3c482e55b38b946d46e38b94e6d46e16e388e55d4d6ad0f48b941b4e359cad1ad604
  decide +kernel

theorem part_lllrlrrllrlrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lllrlrrllrlrll part_lllrlrrllrlrlr

theorem part_lllrlrrllrlrr : start.l.l.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab9563671672a735a362b6650db550b5b538744e55a735b0e2e51b366c36c32db1c5366c6b4da1ad916b64da21b4e55a6d38b9416b4e55a6d38b436d08
  decide +kernel

theorem part_lllrlrrllrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllrlrrllrlrl part_lllrlrrllrlrr

theorem part_lllrlrrllrl : start.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lllrlrrllrll part_lllrlrrllrlr

theorem part_lllrlrrllrrllll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7a738d879d03e2e43b5b21dc0f2cf161ce363b61d86c356c6b9873338d5c39b1cc078ec74b61ce8ec798076cb9c60ed5b300fd1274d9b17383d43a6cb587a0f91d35cc3d40b5ad1d39c6c1ccd8d9b1ce0dd1b335b01d4f436b1c73c00e6b361e1c9a78ac6b366c36cd8394dac71a1b363568e599ad1b36398d9a0d5b1b36395a0d9b361b60e76c1e88ec6cb5a1cec1b6386cc3671cc78d6398f38706ccd8e566b1b3606b4e569ac36b43a6b61e81b363669cc366b35a0dac71e207954e6ad871c9ca5ad9b0da3b618e5369c6680
  decide +kernel

theorem part_lllrlrrllrrlllrll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d9a334d4e54dc6b36c1b1b26b5c3a390d69ad1a6cd6a38738bc46cb9351acd8d5a6b60d4d9c6b2d35ad06b5c0d6e19b5c380
  decide +kernel

theorem part_lllrlrrllrrlllrlrll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7366cd1b60f1b58d83b877036cd8d8d91d6366c6cd873981b4dce03666b1ce38736639c1ad34e5b0d9b36340db196cc9cae51ad36686d8d8d34db61b1c8d9a669b64e30e69c9cd939c81acd8d6b0d5a9ad40e6ce1b1dc38768d66cd873703b1b58d83b6879c06acd8d9b0dac71c9b4733386d8e5c371b01cacd8d9b0dc719b389b4e2e51ad39a6835a7472b4d6366b00
  decide +kernel

theorem part_lllrlrrllrrlllrlrlr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad9a36393730db1c69b0d6a6b61b4cdc1b4db0e5c0d9b1b1a6cc6cdb0db0db1c1ad98d9ce06cad9366c66b435b26cd86d638e6d80359ca6ad46b369b06ccd365a3673640e5a6ccb946b4d3698e719a6d8e341b3635a86b56359b33643a703671a6c7333947366c36c371c396c6cc35a9b61b6386d363981ad3636719cc7333941b398f19b63c0d6b1b336731b01acd63969b38b94366b3583a6b561e80
  decide +kernel

theorem part_lllrlrrllrrlllrlrl : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lllrlrrllrrlllrlrll part_lllrlrrllrrlllrlrlr

theorem part_lllrlrrllrrlllrlrr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b36366c3999c6ac738d8e718359d1acd8d6b0366b361b61e88d9a6ad3586d61d36c3d06d6388e6731ce70f30e706ccd8d99b1b4d81ad3a359b1b360d6b3a06cd8e71cc366c6ccd835ad3a1b40
  decide +kernel

theorem part_lllrlrrllrrlllrlr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r (by decide +kernel) part_lllrlrrllrrlllrlrl part_lllrlrrllrrlllrlrr

theorem part_lllrlrrllrrlllrl : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l (by decide +kernel) part_lllrlrrllrrlllrll part_lllrlrrllrrlllrlr

theorem part_lllrlrrllrrlllrr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d93b30f1c6c7b0ee0d86cd8e70d9b1ae1d8f00dd61ce363b1c6c3a6b3639c03d96c87ad90397269db0eda0d8f1ed06366b1b6358758f381b4d96c3b34079c639e18ed87706c76b583b6839c1ace3570f3870d9b8733706ce34f07369b839b360073c33a4f38c78f0c0ec6e3639c19d35a6c33a6b6187a2f13d17a21b372366c738e61d8d839e1ad399b0ee80738d6c3b0e6c70e784d9d1d86cd8f30f381e760359a6cc6cd35869b34d6b1b1cce4d83c1ba370d366ec1e037326b4e67306cd8ec36c70d9c4d671ccdb0f306b6359b800
  decide +kernel

theorem part_lllrlrrllrrlllr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r (by decide +kernel) part_lllrlrrllrrlllrl part_lllrlrrllrrlllrr

theorem part_lllrlrrllrrlll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_lllrlrrllrrllll part_lllrlrrllrrlllr

theorem part_lllrlrrllrrllrl : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d996f90e9d61ea0dc82f2e9d1d93cd9c383d9907904ecba795a1e86e3872e417574eb0f50f14e5a08
  decide +kernel

theorem part_lllrlrrllrrllrrl : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ba8e364b59b1cad35687366c1b631d3ac3c390e55d35ac3d0f493d143b4cd986ad935b26c72e4e0753c874dac361b3a9d90ec374706e3634d98db19a6ce30e71a6c9cb98e61b3634d9366d86d1cc0d5a6b472d435a6b3586c365ccb9472e4cd698db1b1c9b36341d63572b506cd9b0db01d35ac38f24f466359ce4d86d3639ce31e37181ad636b41ad62d9ab47435c86b58d9ce4d0e9ad60e5b627900f2a751ab39c5e89a8d5d2e9340
  decide +kernel
