module

public import PeakReview.Proofs.MixM2.Part0042

/-! Mixed root 2, leaves 757413 through 775354 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlllllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd68db1c6b0e66b46d8d9a0e71b9b0ee07638d6cce701ad3593696d20d69ad1ad35a1ad35a35729ad06cbc663c669ce70e340dcce706c6b6c7835b191b634db321b671cd836798dc6e03731f30366cc6b58472b714d5a8ece1d86d9b0d874f30eb4e8769ad01ac4d9cda1e1973359b0f478766c36cd80d96e2239ce1c6d9b0db360db1b83d31d9d073681ce366c3738371b879c1d9b0db360db1b806b5a4d6b480
  decide +kernel

theorem part_llrlrrrlllllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd6369ac369ac6b93583996e70e31b63339cd878683699ad3686b4e35a6b41b36364d5cc8397389ab91d9b0ec36cd86b83cc798766c3b3580d61b39b43b834d9ce361e8f0db361b66c06ad41e369b0ee0db361ad86d8dc1d9c3b360da6d039c6b361ce6c1b8d8f3836cd86d86d8dc035ac9ad6906b4d68f31da615da63ad3a0a74e8ae9d850d5a9ad1d69d0ecd682bad35a1b69ad053b1da615e63ad38283c65d98ece0e6d0e9d1e63831b9c38cecd86d9ac1b5368798f4e0e70680
  decide +kernel

theorem part_llrlrrrlllllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrl part_llrlrrrlllllrrrr

theorem part_llrlrrrlllllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlllllrrl part_llrlrrrlllllrrr

theorem part_llrlrrrlllllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrrlllllrl part_llrlrrrlllllrr

theorem part_llrlrrrlllll : start.l.l.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrllllll part_llrlrrrlllllr

theorem part_llrlrrrllllrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8da6b60dc369ae61b398e6686e3a6d40d69ccda61cce98d69c686e369ad0733698da71ad36835a9ab50da6b61ad4d973203acc371acd61f06d35cc366d0dc6cd606d35cc366c3c74d60e66cc6ccd9c1ce8c6d35b0d9b01ad660
  decide +kernel

theorem part_llrlrrrllllrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b366399b360d9c6cd86cd8d9b03a6b46b6399b303671b361b36366b06cd8d4d5d8c86b63674c399b386ce366c03671b361b36366c1b36366c366c686b66399b360d99b361b36366c06cd8d9ac366b1b358365ce31b3399b03699ad386d368d69ad06cd8d4d9ac73300d69ac6cd8d6835cc7336706ce366c366c61d368d731ccd9c06ce366c366c6d360f8c6f38706b4d9b035cc733986ce34da81ccd9b0e71b360d9b1c6e835cc6cd9c1b38d9b0d9c60d9b1b361b36366b41ec7835e70ec0d9a6b351b34d9b01b33670d9cc6cd83a7b186d35a01b34d68d9b1b340
  decide +kernel

theorem part_llrlrrrllllr : start.l.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrllllrl part_llrlrrrllllrr

theorem part_llrlrrrllll : start.l.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlllll part_llrlrrrllllr

theorem part_llrlrrrlllrll : start.l.l.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x735a35a6b43c35a6cd91ad35aa1ce0d731cce646b535a86da3a6ad0732d9936717328d6c6b698536a6ad46b4d6a80b6b4726e1cd8dd1361b336a36d136d1a35a9ab6646b6366cc2735a3d104
  decide +kernel

theorem part_llrlrrrlllrlrl : start.l.l.r.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b335366c6a3a6b6135b1b3986e88d97370c9b2e9d87386dc11b399c399ce393982733535732369ad98435732732ee1c46b98f19ccf0368733670d9c6a3a6b9861e33cc76707387a39c0e7361e1d9b0d639c70f31d9c1cd80d6d60d9c738dd13a71a1b8cd8d9b1d8f0e1ce37441b4365cdc389ccba7987386dc11b3719c399ce393718302
  decide +kernel

theorem part_llrlrrrlllrlrr : start.l.l.r.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x733670d9c6cd835a9ab6435b1b3987333666a0d9ac6e8b744d5a1b358ec798763878dd046cf1b86c399d8e34dd1b809b335a6369c6ae535a0d5a9ab6640d9b1b3586cd63646b98d9dc30c73369c3699ad36835a9ad9078cbb31d9c1cd874ec3b1d98136e1c5d9ac3b358369b43cc76987670ecd6030db871d9b0db360dd13b1d987381b8d9b0ee0da6d1d3d0c7670ecd837441b435a6d1ba2b9d14d6a1ad35a3a7615d8ed30a78add141b3746e1b0e6798ecc393746e0302
  decide +kernel

theorem part_llrlrrrlllrlr : start.l.l.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrrrlllrlrl part_llrlrrrlllrlrr

theorem part_llrlrrrlllrl : start.l.l.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrlllrll part_llrlrrrlllrlr

theorem part_llrlrrrlllrr : start.l.l.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7368d6c6ce60db835b1b3987333671a1ce8da6b6035b1ccd986ccd9c367186da369ad81ccd9c3671b360d69ab50da6b986ce639980ce9ad1b33998739b41b398e66ce0f44e6d1acd81ae6399b30d9b0dd1ae63998399b386ce366c1d35e30e1ad8d9cc366d40743c6736d0c78e6d0e369ad1ad35a1cf017c339b61c3c6cd8786d35b0e4e6d808
  decide +kernel

theorem part_llrlrrrlllr : start.l.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlllrl part_llrlrrrlllrr

theorem part_llrlrrrlll : start.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrllll part_llrlrrrlllr

theorem part_llrlrrrllrllll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b32d9c4d9b16cd88d996cd89b362d9b10d9b26cb6646ad9365b320b66c5ba2dd135a26cd8ba9e645d4ec89ba8b75111b36371ba1c4d9753b239c4f1ba089b32d99366c5ad3623666cc6cd8d6a6c11366c5b3626cd8b5a6c46cd8d9b0d9b1cc89ccb67139c5b3623665b3626cd8b66c419ad362ecc9d9b117664ecd889d4ecc8ba9d99113716e272d16d9b135b3622db3626b66c44ecd89b66c45d9b136cd8888d997993b3623a743a764753b209cdc38bb3626d991d36a27993b3623b31d9b0461366c5ba8b75135a26b362ec9d991764ecc89cea2e75111b3637516e89ad0d9b1d3b30ae9d98537456e8a088
  decide +kernel

theorem part_llrlrrrllrlllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b2e71365b22d9b16cd89b38b66c44d9ce1b615b3366c39c6cd828d69b1b2e9d44d978874e8e995b2856cd8e9d45cea278b90d69b1d98ed82bb1d9b053a9d45cec2829b36356a6c39c6ad42b66c6b361b36395ca6ad050d5738da70d9ce0a6ab67386ce6146b4ea65cc8cb65a764ec8ec9d90bb2751d93b211d2e4db1d85763b0a12d69b2b519ad365ba25cb923a5a763a2b65050
  decide +kernel

theorem part_llrlrrrllrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrrrllrllll part_llrlrrrllrlllr

theorem part_llrlrrrllrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad698
  decide +kernel

theorem part_llrlrrrllrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a395b29ab50d729ad46b4d96e2239c65ce70dc326e38e2dcc6dc1b10d69ad1ad4d686b4d68e5729ab506cd8b5a6c4da6c5bc38c8365cc9ce2e6c45b63c33c67636189b2e64b9ccc46b99b83c66ccdb1b03731e60d9b31ad09e2b714d5a8db361b66c16d9b436275a6b43b4d682eb4d6876444e6c5cd89b8b7116d8d8cd9b18db3686c66d9362239ce1c65d9b0db360da6c3ad38766d0766c4db20d89ce366c39b832db1b1b361d9b0db360db26c1ae440
  decide +kernel

theorem part_llrlrrrllrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46ad4d6835a6b46b535a1ab94d68de19435a71ad35a1ad35a35a6b41ad368d69ad0d69ad1b3620e5729ab51d9b0db360adb361b66c14eb4d8766b415d69b43b4d68286e2b9c5395e28db1e16d8d89d9b0db360b6cd86c44739c38aecd86d9b06d361da70ecda0eb4d686d9064e71b361cdc196d8f0d9b0ecd86d9b06d9360e21ad35a3b1d6985798eb4e0a74ec2ba7614356a6b475a6b43b4d682bad35a1da6b414f31d69b05798eb4d828366c5e63ad382f32767113a76174ec889ae4d8bad368769ad0766c4da1d8ed30f31d990640
  decide +kernel

theorem part_llrlrrrllrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrl part_llrlrrrllrllrlrr

theorem part_llrlrrrllrllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrllrll part_llrlrrrllrllrlr

theorem part_llrlrrrllrllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3a36a750d9ce2366c5ae4d689b4d8b65b89cb910e674e86ce61b362d9b1366c5ad3620ce57389af116da32db646c4eb465d96c8da22794ea2d996d324738b9b13c5b88b6c9b16d9362766c4db322db3626d9911366c5b3627362e6c45ace6366c36cd86d86d9360e21ab53568eb19765a3b3622732eb1d99113a745d932ea648d69b17664ecd88bb32766c44ec9d991753b32226e2dc4e5c8b6cd89ad9b116d9b135b3622766c4db3622ecd89b66c444136a6738b7326d91365d3887339c5b93689b2e7106ad472e4b99cc64cd9cc5cce6c2733670e71cd83874f233666135a5d32ec99267370b712e9b1b4d85d6c8e8ec9b6424f25d25b38b69c4830
  decide +kernel

theorem part_llrlrrrllrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrllrllrl part_llrlrrrllrllrr

theorem part_llrlrrrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrlll part_llrlrrrllrllr

theorem part_llrlrrrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd9cc6b60db63a0d8d6c7474e8d69ad0e71ce21d8e399b4e86ce7106c374e1d86c6b66c9ad90d6cd8da839c0e66ce1b39c1b38da6d0da6c6b4da06d35cc35b1ccda606d38d69b435a6d1ad35a0d69ad1ad35a1ad35a35a6b40d731ccd69c1ccda70d69c6b4da01b39c36c369b46b4d6874e35a6d036c761ce369b4399b4e80da746b4d6874e369b41ad35a35a6b435a6b46cc874cd69d0e66d3a0d69ad1ad35a1ad35a366c406ad4d68d66b1ab5035d3a26b991d4e2d97326cb9913a65ab64d5b221b64da356b64da89aba7141b4d6c35b1b3643c73682d9b31ccd991b2e64d996ce21b4d6c35a6ad413a7474ce64d973886cda6b506b473369d0d9ce23665b3626cd8b66c435cc6b646ad93996cc8340
  decide +kernel

theorem part_llrlrrrllrl : start.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrll part_llrlrrrllrlr

theorem part_llrlrrrllrrll : start.l.l.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad4d96cc8b5a9ab644db45e2356c9b32d9916ad4d996cc89cd5a8b6b443665b362738b66c45b2d993665b36226ad4e65b322d5a9b2d9911b3635a6c366c6cb94d682b66c6cd86cd8e5a9b05366b1b34d9b056b4d99b30a0da6ad45b4d5a89cb91ab5365b322d5a9b2d9913b45d886cd9365b32365cc9ccb6710dad47356a0b665b326cd8b5a6c46ccd98d9b1b4c89ad4d5b235a9ab6410
  decide +kernel

theorem part_llrlrrrllrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ccd69b0d69b1ad35a0d69b1ad35a1ad35a35435b1b3661b3663666cc82d69ad1b8add14d5a86b4d68e9d85763cc29b8add141b2b7474e86e14d95d8f30e9d0dc73a8286ccd698d69b1ab535a0d996cc9b362d726c4135a6b46b4d686b4d68d69ad06b4d68d94d56ca1ccda70d69c6b4d68369c6b4da1ad368d9b105ad35a3cc75a7057663ad360a74ec2ba761435729ad1d69ad0ed35a0bad35a1b644f31d69b05d98ecc888e657663ad360e9b43a761d8ec829cdc38aeb4d686da6b41b535a8798eb4e0ecc9d050d69ad1e2b714d6a1ad35a3a76174ec89e2dc446cd8b745ba89ad1366c5d3b0ea7439ba0a08
  decide +kernel

theorem part_llrlrrrllrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68d9b136716b4d88b5a6b46cd89b362d69b11366c5b362738b66c45b362d9b1366c5b362235a6b17664db3622ecc9b66c44ec9d991764ecc889b8b7139722db3626b45b66c4d6cd889d9b136c8bb3626d9b11116b4d8bb32766c45d993b3622763b22ea76444dc5b89ad16d9b136c8b6cd89b6644ecc9d9b117664ecd88889b362e9d45cea278b9135a6c5d993b22ec9d9b113a9d45d3b2222d9b173a8b9d44e5c89ad362ec9d991764ecc89cea2e751110
  decide +kernel

theorem part_llrlrrrllrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b4366c5b3622d69b1ad35a1ad35a366c44d96cc9b32d9b116cb664d996cd888d9b173a8b9d1397226cd8bb276645d4ec89cea2e751116cd8b745ba26b44d9b1753b22ea7644dd16e8889b362d9b1366c5cb93622d996cd89b362e5c9b110
  decide +kernel

theorem part_llrlrrrllrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrrl part_llrlrrrllrrlrrr

theorem part_llrlrrrllrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrlrl part_llrlrrrllrrlrr

theorem part_llrlrrrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrrll part_llrlrrrllrrlr

theorem part_llrlrrrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce635b0b5b1ccd984da6d85b4d6c23666b4d874e35a6b416ccda70d69b1ad36826cd98e66cc8b5b1ccd910db1d174cda70d9d38274e2d6c6b98473369d0d9ce22d69b46b4d686b4da35a6b41367389ab645b33664e65b36220da6b61ad8e6730739b416b6399b30e66d31b4e35a6c0d9b46d35b026ce6399b4c3699b4c6b4da35a6d039ad1b4d6c0b99ad386b4d8d69ad06b4d8d69b435a6b46b4d681ad8d9b30d9cc73369c043745e26b46d356a2e6b513c5c8732da6d44d5ba2356c9ad916ad9365b3226b53b22da6ad441e2e4d8dad45b5a26b436c735a1b16d35b0d6a6ad90f1e820
  decide +kernel

theorem part_llrlrrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrl part_llrlrrrllrrr

theorem part_llrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrl part_llrlrrrllrr

theorem part_llrlrrrll : start.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlll part_llrlrrrllr

theorem part_llrlrrrlrllll : start.l.l.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd56a8b66c4d9b16c8d9aac5b3626cd8b6436716d8db09acb645ccb664d6a26cd8d9c2d9b1b24d66cd85b3636708b565cb26b52d972445b32d934b569a4d96c96cd89b363662d9b116ad693565b32226acb664d696d3a26ccb645b2e9935a88b66cb64d4b56a6a446b362e4d69ad168b566b58b135966b4d8b645b359620
  decide +kernel

theorem part_llrlrrrlrlllr : start.l.l.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e761a73b3839e6035cd99b8d835e676380db31e80ee31d0dd1e8679c76387398738dc0753ce398f1c07ca31b339c3b1d83b1e66b60399d6c1cf30371b1ce6c1b36366c3c61ce363a70ec6cd8770f00dad4d96c8e6c9b50d9b1b3606d8d3671b383ccdc1b4d8e583b1b36366c35a874da9ad900ec761d8763c1b368f3879c1d83a6761db01e71b646cc73360d99ab935a36a9a8db269b00dd1e19ccdc3b0e9d9b03786e079b1ce86cd836d368d9b4366c6ce01e6c6c7383ce36398ec6b1cc738f000
  decide +kernel

theorem part_llrlrrrlrlll : start.l.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrlrllll part_llrlrrrlrlllr

theorem part_llrlrrrlrllrl : start.l.l.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3635c9b0d96c9b2d91b2d9396c82d66c6b361b58b54d5a35a5a9ad04d9b1b361ad35a35a6b05b355aa235a6c6cd86b4d68d9b4172cd8d66c365a6b46cd826cd8d9a369ac6cd82d9ab44365b89b2d91b2d64d96c86ae64d5cc8d96c9b2d905b36c2d6c535a56cca35a5b4a6cad9436c7616cd8d9b0a6b62b66cd851ab4b5a53656d2826cb65356a39729ab50d96ca6cad946cb65395b282d5a9ad16b4d89acb5a4d696b48b65b26cb64446b535c8d9b0da6b46cd82d5a9ab51b3586b5356a366b04d6a6b46d35a1ad35a369ad05b362d64da6b45cd220
  decide +kernel

theorem part_llrlrrrlrllrr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e8cf647b03c71b363935b9c1ccdc361ad8dc07638cdd87ac19cecd83b33666cd80dd875b3006b66c723e5078f0cf38d86cd8d86e71b839c6c6c1cdce39c0f26cb73803738d86cce73606d9b0d6c1d35ce360e9ae71b01b66c398ec746d9b1b360367631d66ce1b36366c039c7386c6cdb18738e70d8e6798e00f1c78f06b73836c6c36c6e0ecc6ccd86db0d9b1b01d8d8e63b1adb81d98db036763b075b1b076b60eb06cd8e679c73036731d9b1b000
  decide +kernel

theorem part_llrlrrrlrllr : start.l.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrllrl part_llrlrrrlrllrr

theorem part_llrlrrrlrll : start.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrlll part_llrlrrrlrllr

theorem part_llrlrrrlrlrll : start.l.l.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cad53568d66b0d56ca6cad946ad60b566b1c6cad4d56a384d66c6cd872b54d5a8d69ac16cd9a5a2356b4b4356a6ad51ad61ad35a35b05ab5355b28e35a6ad4626cad94d95b28d69ad0d5a9aad51acd682d5b26ad45c9ad935b22e446ad65a0
  decide +kernel

theorem part_llrlrrrlrlrlrlll : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x73670d6c8ece1ad8d3983b1b6706d61cd9b19ad8d03b386e71ce0763cc1b8b4d9636969ac365a9ce2d46b4d95a0366e31b9361b64d8e5b89b9072f3870ee1c6cd66cc3ce0359a72b4d356035acd6366ab4366c6cd81d8f90cd969ac6cd9686cb365a366d01cb9d135c8d6b3706e3ce1d9c06cae50dce3706b46bc6763c0d5a738b40dcd87878cf3b03b1e1b606d9b0dcd60f1c7a70f4e806b4d5a8d5a9ab35600
  decide +kernel

theorem part_llrlrrrlrlrlrllr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3718da6c35b26c72d93720e5dc38770e366b361dc06b34d5a6ac0d99b386e336366c1ab94d5d8c8396e26e46b66c36798ece035686e71c363763c1acd941e6c3c3c6761d3c37036cd8e6c1e33ce1dc0359ab46b4d5a81b363a761763cc272dd10d726c738ece1b0e74f3035a0e5d3cc34e7381dc38f3871ce1d3cc341b680
  decide +kernel

theorem part_llrlrrrlrlrlrll : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrlrlrlrlll part_llrlrrrlrlrlrllr
