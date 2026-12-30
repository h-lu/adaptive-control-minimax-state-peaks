module

public import PeakReview.Proofs.MixM4.Part0025

/-! Mixed root 4, leaves 509391 through 529225 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrlllrlrllll : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d363b42db12d69b1d685b624da66d31725ad38d69b42e92356ce26adc7845b2cb5a4b5a665b369890
  decide +kernel

theorem part_llrlrrlllrlrlllrl : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x738cd3671b2366b31b668736386d35a8d6a6ccb6660dc740eb5a383a6731b386ccd86cd666c4dab58d6835ad37435b06d9cc6b60369b646ce8369b46b6c6635b63306e39c075ac703a66c66a6ccd9a6cd83a5b49b34d66c0dad1ad360e71391cce399b1ccd8334da6c71b8b6ac8e586d68b69b1ad81acd638e6716cb5c646cd8b9c43ad45b36396c06ce36366c6c3666c6b43c5d1c9ad361b2da64d9c35b26d06b4d8da63681ba3b68c39e50e669d36361ccd399b010
  decide +kernel

theorem part_llrlrrlllrlrlllrrll : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2e998da8db361791ba4c72e936b89e41b335a6c0b66b1d87932d4e599e4c84e5a6c6ccd616e932d4e5ad2745d289b6366c359b0b66c6ad8436b4e98e8ec46d5b19d885b533b1789a9ad361ad90bb19e2cb535a66a84366c65cdb09cb5a4e1ccd718b5b196b6906b5c1b3a62da65b4366c5b2da64386e2cd35c65b89ba2c38d969a9b362e65a185ba4cd35a65ba474c339969a6cb9939618b5672ad46ab65a6891b8b6ce235ad26e4397274bac8369b16cb5a646da34da2d9b10d96b46d2d91acd68365d709cd68b8738b97621ad365ad06cda62da65c8d9b16cda6236c0b5a65ada46d31acb59936d06b586cb69935c3665b4361ba2cd35996e89e4c368e9969a6ce62d968610
  decide +kernel

theorem part_llrlrrlllrlrlllrrlr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ce70db0e6c636b89b361b61b4d6b0da6c0d9d38761b631cbc2d5b362396b626b690e5c9b52dae20d69ad1ad35a02d9b1c731ad34d91b636c366c3666cc16b93a3399399b1b235b2791c9b5b236706b608db361d91ada6e86d86da216d9a366b4366d8d8733668236d1b361b36c1b4b6c8d6c1b4da369b4366c1b3632da5b36235b2790d9a65b36326d35b20da5b26cb5a6478d368b65b20d69b1ad35a1b3606cd8e370d9b1b1b60d99a635a6b691cc6ce5a36706d1ad3a5a36636c9b360c1b34cd9b46cd86e386cb6c35b0369b1b361ab6a4d5a35a6b40e59b2d91b8d36c6c1acd35a9b4366cd804
  decide +kernel

theorem part_llrlrrlllrlrlllrrl : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrlllrlrlllrrll part_llrlrrlllrlrlllrrlr

theorem part_llrlrrlllrlrlllrrrl : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad66c6b4635d330d5ccf270d9b0ec61cb6731ad8720ec66d1b664da8369d0e716cba86cb9686d5a9ad4336e22e5ad589b44f4c674c5b599ad4336c886cd68ec366b606b4e98d96b0dc9b16cb647338b726c43b1c707332d6ce235c5b3626e90e5c9ab935b38835d25b26b4da5a1cd5acc34b5d24dc96c8366c6b35a1b60d69e472e93872e4d69d906c6cb64d69a3696c9ad3968306cd8da2e66c74cda1b3366c1c8da67339c359b0c396b53a1ada740d69cba86cb5a1d59b438db22e67525b48e99cc5d638db221b356a3b0d9b1b2d81ace98d5ac3726c5b2dc647338b69b10dad1c6cd6c018
  decide +kernel

theorem part_llrlrrlllrlrlllrrrrl : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb64e5ae4396e435b34d9b06b9359b381d8d99b06d63a3ad06b6368369d1da713b072ce9d06b35a69ad86c35ab35a30b67386ad98c5b6362e990ed3871b645b3666c6c36b8c20d9ad51b36b606cd8d872d9a731366d0eac5b06d59ad0f0f18e9d1d70f0366c5cc9ab662da6c46b58d6936d506cd398b666c5cc8daa6b58d6900d753b11b2d635a399cc6c6ce1d886ce363b4d8399ce1b31b2d6c4db54396c0365ad1b466cb5a365a26cb5c8db23365ab51b2d911b2d9366ad0da6cd83369b46d35a13696b49b2b5356a1cb935a6b5071ab5356a356a6ad421ab54d56d8cb0db1c69b63626cb5a3a34d96b51ad10369b0
  decide +kernel

theorem part_llrlrrlllrlrlllrrrrr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b33596b46b43730d6b4d68d96b41e43699ce8dc74369ce06b66b4760732e9d1e4f286b4d86cd8ec036a7661ce1b6663a3ad8c703674c760
  decide +kernel

theorem part_llrlrrlllrlrlllrrrr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrlllrlrlllrrrrl part_llrlrrlllrlrlllrrrrr

theorem part_llrlrrlllrlrlllrrr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrlllrlrlllrrrl part_llrlrrlllrlrlllrrrr

theorem part_llrlrrlllrlrlllrr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrlllrlrlllrrl part_llrlrrlllrlrlllrrr

theorem part_llrlrrlllrlrlllr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrlllrlrlllrl part_llrlrrlllrlrlllrr

theorem part_llrlrrlllrlrlll : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrlllrlrllll part_llrlrrlllrlrlllr

theorem part_llrlrrlllrlrllr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6caba6731cce1b2d684d5ce398d66c2399c5d8cd8eb466899ccba665cc8c35696ca939726ab651a8
  decide +kernel

theorem part_llrlrrlllrlrll : start.l.l.r.l.r.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrlllrlrlll part_llrlrrlllrlrllr

theorem part_llrlrrlllrlrlr : start.l.l.r.l.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad5c8d959cce6363588d99ba4dc8c3724e96d49acada6651a8db39d0db0765366cd61b3606cd9a6e360d69cb660f29ad5836b1c6367694f286d8373391cb3a6c73071ba31b34d3669367386c731ad8d8c371b1c9ac6cd6364c357326b2d9c61ab4d506cd66b0d9b01cce63b6360dad63966cb426cd87361e58d69b26d1b3360b6d39588eab51981e5b4d8ec0ea6d9472d672e87603a9d9876663b63601b3638b4b5a6e86da16cd8935669696b358d6a366b42d9b448d69ab9916d66b140
  decide +kernel

theorem part_llrlrrlllrlrl : start.l.l.r.l.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.l (by decide +kernel) part_llrlrrlllrlrll part_llrlrrlllrlrlr

theorem part_llrlrrlllrlrrlll : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738b64e716c8b66c6d85b3636c26cd8d6c2d9b1b611365a7362d916cb9936696d8d888
  decide +kernel

theorem part_llrlrrlllrlrrllrl : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36c8d9d839b1b360d69ab51ad35a1b5a366d0369ad361e4e873c8d7341b36366c1ad356a35a6b50dad1b35a0366b49d87631ae4db2369c1ad4d5a8da6d0d69ad1b3606cd8b56cc6cd13a5b63588e5acd627356cc43a6b4d86b363a9b06c6b935b3620d5a9ab51ab5356a1ab5356a356a6ad403699ad93686b5a9c0d9d871b631cd8ec3986b631ba3669b0dce66c0d9b1b0d69ab51ad4d5b321b4d68d68366c6d81b64da369c3a71b1ce0e4d96acd627359ac46cd6c6b43b3606b935b348da6d81ad35a35a9ad435a6b46d3681ad8e80
  decide +kernel

theorem part_llrlrrlllrlrrllrrll : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b6698da8d7331b50d6c9b46d4da0db18d9b1b2d86ce369c3666ce0e91acd96c6cb641cce6367306cd8d9b0e4d6a6d46b64d6a1ad4e8d6a6d41b3636c0d9b1ad19d3369d0e99d30e701ad358b65cc6cb51366cd8d9b08d9cc6cd83669ac732e9d0d95cc86cd96c6cb641b3670d7301b3a636c0
  decide +kernel

theorem part_llrlrrlllrlrrllrrlr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd9b1ad836cd358369b4365b36366c346ad9b1ac60d9b26d6686cda1b59a3b0e7036731d0e9c74e1cb986d9b0d8da8e66c36c706cd8d9b0da6d16b54da1b4d8b69c41ce398e670d6c9ab5991b4d6d21b4cd9b40d5a9ad94dcc8d6ccd89d69b40da9d46d93a806cdac72365b1ad1cce366390d99b1b6c706b358db174e86b406b63a2d6c6d135b1b45cb635c8c366c6cd866cda6b4366c346cd8d9b0cd9ad35a1b361b0356a9aad94732d9b1b13665b3636c301b36a74366c0
  decide +kernel

theorem part_llrlrrlllrlrrllrrl : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrlllrlrrllrrll part_llrlrrlllrlrrllrrlr

theorem part_llrlrrlllrlrrllrrr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccd6399c6ac4e6cd8d96c0e6cd8d6c1d6c0d96d26b4d99b11b364db360365b26cb646ad9356c86ad4d5a8d69ad0399b1ccc6d31b38cd9c70d9b1b30db1c1ccd399b0e4e59ccd1b36366c1c87334da63a5c9b3361ad8e83669b361b4d8d9c366c6ce0db1c06d98e5a6cd0db361ccce66366c6cc0f49c369b53a46b4d399c6cc720732b653995b28d9b1b16cd8dc26cd8d70b66c6b610d56a6ab546cb993996cc80d9acd9a26d86cd86cb59ac635b21b2d99b136c8d69ad0d6b49d86cd81b2d9b0cd5b31acd618db1b34d9b08d69b34732e98e65cc87669b360366c6b616b3668db1b09d4b66c6ad846ad62d5b1ab5139b2d8d96c80d69ad1b2d9356a1ab5356a356a6b4035b1c6cb64d6c872d6c740
  decide +kernel

theorem part_llrlrrlllrlrrllrr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrlllrlrrllrrl part_llrlrrlllrlrrllrrr

theorem part_llrlrrlllrlrrllr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrlllrlrrllrl part_llrlrrlllrlrrllrr

theorem part_llrlrrlllrlrrll : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrlllrlrrlll part_llrlrrlllrlrrllr

theorem part_llrlrrlllrlrrlr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4da39c359ad1ce0d5b3626d91b4da1b64e8d86b5a4db2366d0ea746c0e99b1b4e361ab535a8da9b0d5b29ad46b53680d969b5368e70da6c7381ace71b1ce3603999a9a9b4da398e5cc369ad1b86cb41ce2d64d36c71b1b386d38d8d9b06cd8d06ad59a8d6d3369035a6b46d35a1ad35c8d683674e1b30
  decide +kernel

theorem part_llrlrrlllrlrrl : start.l.l.r.l.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrlllrlrrll part_llrlrrlllrlrrlr

theorem part_llrlrrlllrlrrrll : start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab39968b996c9cd8e2d9c44dab45acd5a88
  decide +kernel

theorem part_llrlrrlllrlrrrlrl : start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd39b1cc6cda360d5a7639da0e70d9ad1b035b49b2d6a740d6d38d1ba38e4d69b46872d6a70e5ad93680
  decide +kernel

theorem part_llrlrrlllrlrrrlrr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3637439c36b46ad46c35e4e87663b381cdc1b6356a360e9e46cd368d69a1ae8db38d81b36366c1ab53656ca365b326b2d7190d9ab51ad35a81b698db4e0dad1d31cb935a36c703b63875b61b06db1c39b3636c0367374874ecc3a76c60356a6cad51b638b6c7135b1b16b63621ad5a8d69ab500e6c71ab6536a1ad8e365b26b640dad4b91b3636c1cecc33744d996cc9b1ad239c6d3686cd81b3a366cd8d83ac36c70d6a6ad91ab6646cda360d9ce1b60ecc76761b06ce38dc36ce636c06ce669b38e701bb30e9db183741b362db1b135b1b19ad8d6236699b36c36346cd8d3366d1ad35a1b361cc0d69ad1b32d9b10738d72a6d4367300
  decide +kernel

theorem part_llrlrrlllrlrrrlr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrlllrlrrrlrl part_llrlrrlllrlrrrlrr

theorem part_llrlrrlllrlrrrl : start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrlllrlrrrll part_llrlrrlllrlrrrlr

theorem part_llrlrrlllrlrrrr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b58d3969b363473630da6d1b61b363869b336cd0ecc366c760da6d1b361b637036c60d56d4e46b4b6c9b51b474ce1c836b1cb4e66c1ba1cd6b460d6a6cb5916b535b226d6a2d690
  decide +kernel

theorem part_llrlrrlllrlrrr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrlllrlrrrl part_llrlrrlllrlrrrr

theorem part_llrlrrlllrlrr : start.l.l.r.l.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r.r (by decide +kernel) part_llrlrrlllrlrrl part_llrlrrlllrlrrr

theorem part_llrlrrlllrlr : start.l.l.r.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrrlllrlrl part_llrlrrlllrlrr

theorem part_llrlrrlllrl : start.l.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrlllrll part_llrlrrlllrlr

theorem part_llrlrrlllrr : start.l.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x72ec4
  decide +kernel

theorem part_llrlrrlllr : start.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrlllrl part_llrlrrlllrr

theorem part_llrlrrlll : start.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrllll part_llrlrrlllr

theorem part_llrlrrllr : start.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e666cc764d986cdd0dd1bc83b1c365ce89ac3656b5a99b8ce43c9c6ad363a59ad380e74e81b2ea7135a06d98d95b30de4669b52cd1ec8f90ecec361ed8e03576683b6618d5966c076ae50e560ea5972d57953973638d9c23741b3613a5969d9c6d8d83e43d1ce0eb931cc35a6d07c943975320
  decide +kernel

theorem part_llrlrrll : start.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrlll part_llrlrrllr

theorem part_llrlrrlrll : start.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x792b9788d697b135b2d4d9b060d69f178f08fc50bba78511d395d3c574ec2379421b34b6693ccb673873847b397221e3c1d5d28f09766c4ecb64765b21d95a8ead41d5aa3ad4179723b2e43ad1d60eab54755aa08ecd89ec4ec8e70ead47876382ecb647996cc8768ed07563b0ec7043c736839ab1cd848ecd272e4e52ecd272d3c52f2d991da8763c1d8e311be2e4d487368dd06d8e240
  decide +kernel

theorem part_llrlrrlrlrll : start.l.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x73ca8e3b31395a6d38e51b32e9d135c9b1cd8d8c1b5a356cd907365763a2d90dd40e751c5ca6cd95a8e3566b938b72711c36c71b6382e5ae5689ae910dab546b687386e38dca6c3c1b8cb66e1b1365b26b46ce6b0db0c3656ce3626e2d6358d9b86cd86cdb06c836a6b946b5ca0dc71b8c5cb926cd8d9b5a0d9b834dc71ba8e1a1b336399c34e6e1c739c386c8e746cd5a8738da6b3581b36366da06cc6b968d9acd4366e0d5ab51ad356a1b36b40d9c06d69972e48d55b370e2dc71b8901b636c398d39b4713656a72d935c8d39726b91a1b46ab664dc66d1ca69b4b6b4397236436c1b56a38d6b49c1c9ab35c9b45b4e238e65a9b2db0e5c8e4e5b1ae461c36c66da5728e0e980
  decide +kernel

theorem part_llrlrrlrlrlrllll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4da396c8e4dc6d18d5ac6ad61ad4b5a4731cd8d6c8c2d66b16b35a26d2b5ac46cb69395b21ad35a2d69ad135b15ad35a2365ad26cad6904d71b467326d2d6b0e5b48e4d6c6b9185cb68e5c8e4e5b1b918d6c5acd686d62da46cc6cb68d96c8d0c35b26d90
  decide +kernel

theorem part_llrlrrlrlrlrlllr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b365a8d69ad0dac5b5a235a6c35ad1acd686cb6c46d383696c9b4b646b4d686cb53696d23366c6cd846d361b2d365a35a6b435a72d16ccd988da6c0e35b26b645b4da26db0ada6d11ad365a2d69ad136c56b4d6886b4d68b69d1371b166d3a235a6b45ad35a273362b5a6b441b0e5b46b91c9cb635a346cd99cc3356a6cb6436b466d68c3670db316b4d9686d2dad11b381b46cb6c3972364d96d872e46cc371b16cd8735a2dc46cc6cd8b5a6b436b45b3623670360d6c70
  decide +kernel

theorem part_llrlrrlrlrlrlll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrlrlrlrllll part_llrlrrlrlrlrlllr

theorem part_llrlrrlrlrlrllr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1aad539b1ce1c9738dc39239c65ce326d68e6b50e5b82dac6cd5a872db04366ab546b4d995b328365b26d0d5a6e38cb546e32f14da6d61cb616cda35b086d5a35cab541ad93a0
  decide +kernel

theorem part_llrlrrlrlrlrll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrlrlrlrlll part_llrlrrlrlrlrllr

theorem part_llrlrrlrlrlrlrlll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b35ad0e6c36a6b56a1cda0d9c3c71e3878e0d5a6d9c46cb4d9b1a6ce306d9b13acd60d9c6ce1acd6366b01b8d72b50da9d946b4d65ac81cd8e1d3995e239aba643b326acb671991cd5aca0db1c0d9c71ce386cd66b0d6cc6b660dac6cda06cd8dc1ae70dd1bac0da6b60d5ab351acd4d6c6c69b636306d4d6cd036731b3606b6358da69b383a6c6ad58d8366b58d86d3a60da9e46ce6366b1b3581cd36c39ad340d9d386cd8369cc74e1b53a723d41ab9359b1a8db46e606b38cd8d66b46738c36699b331b363366c60d5a9b333561acd63659b2c06ce635b00
  decide +kernel

theorem part_llrlrrlrlrlrlrllrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d9b1b360ead9a0e66e1ccdc1b2d6c3666d80e9b4e1cdaa0de4759ad06ce3670d69b1ad3606d69d0d66b61acd6c03665aa72b6711b4d8b6c71a4d6c716b53621ce8d5a6b940d6c716d5cc276638e70dd9c1ec06cdb0e6c3636356a6cd86d36c1b1b0d9b1ad86cd86c6d366366c361b336371b0d8d69b361b3686c0dc719a6cb63968d8d86ccd8d8e66c6366c6cd86c6cd8d9b0d01ad3568e55b4e326ce2e5439c6b4d680e9ab668e1ba1a74d8d9a6cd86c356c6d4c3a6b531e81cb99368d671b363689b59c0e99ae5381ab668e70e366c7386cd8e70356cd1c6b36359cc361ad5b3460ec9ac739c1bc1ad35a3a70d69ad1ce06b5359b1acb983ad60d9b1b361b36366c035a71ccb9535ca1b35a700
  decide +kernel

theorem part_llrlrrlrlrlrlrllrr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e37660da791d6b035ae346cdd03569ce3634dc7186e333666366c7386c6cd8e70c1ab566b0d69b3336660366b4d686cd837929b721b965da8f236236e56906d8db0359b2d1b361d369c366c73607536359b2d1b06d4e3669ccd86c36c6d4c1d2e671a36cd68369ac6ce1ad3968d9cb0356b1b361ad98e4e6c6e07536359b2d1b01b4cd729b4367307657a70a365b26d8db0cb66c6cd86686b2d64ec7465ad8d68cd80d9ac6cd80
  decide +kernel

theorem part_llrlrrlrlrlrlrllr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrlrlrlrlrllrl part_llrlrrlrlrlrlrllrr

theorem part_llrlrrlrlrlrlrll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrlrlrlrlrlll part_llrlrrlrlrlrlrllr

theorem part_llrlrrlrlrlrlrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x73d0cd9b31ce0dd1ae536b06cd839a6cd8d86e6366c6cc1ad9b1b0da6b6381d3b0d9b33660ec66b4d99b301b8d5ca6b94366c0e6b3586789b5b136b5837261b34d9b0d6c6c369b3366c0d8e96cd35b09ba436c6cd8d986ccd9c359ac1b1ccd8da6c369ab66836036c9e1c9b53723a7073362d6c6c4d696cd8d623696d3589b35b10e6cd1b36366c1b1acd98d9acd8360794e6b49c76272d99b137236c9c0366c6cd86cdc1b26e36b439c6d6839c6cd83661ad98e6b60d8db26e439ad19b36c30d9ad1e4d6c73073668d6c73606cd65b0db1b6681b3636072d98e6c70da73986c736386cd8dc0e999b4e346ce636d434db1acd86cf036731b3600
  decide +kernel

theorem part_llrlrrlrlrlrlrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrlrlrlrlrll part_llrlrrlrlrlrlrlr

theorem part_llrlrrlrlrlrlrr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d636635a6ccd86b6360da6c6c73638736361b38e8dc70d6b46cd686ce70366c6c0dcd8e1cd9b1b06b93673a1b60e6cd61c6d8c6e3729ad9439b00d5ad346ce3634d99b1cce1b21b68d69c9b58dc40dc9b9c1b358e8e4da9b46b5a372d06e6369b079c3b01b8e3a936c6c78e07636666b1b66c36e435b31ad9836b4e66c1b366c366cd80d9b1ce1b8d681b338e6e4786e6386cce6c6e0e5b363b035b361ad9c073363a791ad00d9b1b8732d9c4ea1b3a6d4366c35d1ad4d6a1b37006dc8dd3b0f0f4436b90ec6cb666cc73436cd6381ab65cd8e00
  decide +kernel

theorem part_llrlrrlrlrlrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrlrlrlrlrl part_llrlrrlrlrlrlrr

theorem part_llrlrrlrlrlrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrlrlrlrll part_llrlrrlrlrlrlr

theorem part_llrlrrlrlrlrrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad3995a8d5a9b8e32e650d5ab46ad56a0dc98e6ad546ea18e6c6b8726e38c6b56a359ab436a5ad5a835a70da6d61cb6873071b58dad0e5b60da70d9b46b8748d5a6ccb646ad4d96c86b3968cd69ccb641ad93686b3568d69ad0dac5acd968369c0e1b4cb94d96d26b91a6b93a238e71b19b8e26b56a366b43696d2369c369b5872e47486d06b5386af1c64b71b8669b4da396d434d136a5ab4e6c6b919a2390
  decide +kernel
