module

public import PeakReview.Proofs.MixM4.Part0037

/-! Mixed root 4, leaves 745940 through 765236 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrrrrlrlrrlrrlllrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b636c760e99a732e9870e6e1ad98c2e9ad9a16b998d89b2e643672e635a1b59ad06ce39c3671ce05ad8d9b1b60e669cce61b8db039b361ad98e702356d3346b64d687356cb41cd6cc3872e6358d93573346b64d6cc8357331ae6358735ccc06ad4d66b0d5a9b2cd96072396b6272b46b62e35ad886cb4d6b19732366c5ad89d38b41cdad0e32d749b135b31ad4d6b21b6ac1ad16d4cd5b2d135d220
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlllrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b365b1ad90eb60dacd9a1e0da6cd89b59ad07366c6b60ed80d9b1ab4d686d35a6b40d6c6d83671b16b58a6ccd9b0d9b11ace668d6c9ad0e9acd9681cb66c64d5b1ad91ad63235cc6b1b26b3668d6c9ad901ad356b0d69ace5818d66e2d1acda5a1b9c63359ad8b41b361ada36c4dc39b5870d69ad1b4a6cd6c46ad68d6a6b6439b5a0366b46cd5a830
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrlllrll part_llrlrrrllrrrrlrlrrlrrlllrlr

theorem part_llrlrrrllrrrrlrlrrlrrlllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd66cd83c35a399b526d0d9b2d8d6c86d5ad06b46b633999cce61399b5883a7436ad1b626e1b6386cd8db0ba535b346d88d6cc6b4d686db01d8d6b4135b26ad1ad8b8d686b365a2d6e26ad06ccb66c36726c5b8c88e5a9ad8b46b62d39ad8874e2d7331939728e5cc9ad8b41b6c38ad726c4dac6b4d686da1ac5cd5ac38d68872da5a3a35b171adb11cb5b160d69ad1ad361b9362d69ad00
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrlllrl part_llrlrrrllrrrrlrlrrlrrlllrr

theorem part_llrlrrrllrrrrlrlrrlrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrllll part_llrlrrrllrrrrlrlrrlrrlllr

theorem part_llrlrrrllrrrrlrlrrlrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ccd9b60dcc366cc760d96cd86b66c0e5cc746ccdb1b0dcc1ad34d9a369ad1b36036cd8da366c706d666cd3a039b1c6cc79c1ad8db360db836c74366d1b361ad9b01b6c71b30dacd8db0d9ac700d69ab51ab56a169b4b5a63656b530cd16ad5366b435ac6cd832dc53569b1ad8d86ad4da35ad89ad065ce286b5a8d6334d95ad4e1b2b69919b22d9b1b361b66c1c7389ab6535a35a9ad436596d36836371b68460
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b638d98d69ad1acb69b1365b3621acd68d68399b1b61b36361acd6365b3626c359ac6b40d9b1b1b5b1ad81ae671b86b36606cd8d8d8db363666c06ad4d6a36716b389b8e2db1d84366c732e64d5cc81b4d731ac6c8db1b86733399c35a6b0366d1b39c71b860d66ac6cb37161acd6359ab00db1d8738738c3966cd3364d8d5a91ab35a6d0d9ad3a06d8e36635ce26c6d34b46b4d5683a707336368e6c731ccd35cc0d69b46b368736366c0d72d93721b34d9b0d9b36035b1b363731b06cd8da6c3671b4da06e99cc359b1b360366b51cd6a0db1b19acd9c70d69ac1adc6c36ad9981b36c6e18d9b71b01ace58d96738b0e59b2c6cb36c6d685a07380
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrllrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b366c6c6d839acd99a0f30d9b36cc6c1d8399ac5a6b62d1cb98d721b362d366e19a35a66c835cc6b60dc6c66b3666359b06d9b0dab6606cdc6c6366d9b01ad4d672c356a6b365818d6d31b87387333665cc336b185cdc2e4da997321cb98e365cc6b46ae99a0d9ac6cd87360b5b4c6b5396c8735ac1cccd9c6c3636b1c11ae6635a6b439ad60dad61c39731ac6a6b998d6a6b41ad635a6c36b580d69ab46b4d5a830
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrllrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b98dc336731ad9d0d60d9b363636c1ce666ce3980d9d38dc31b366db0d80e7166ce2d1b34d8b4d6b1b705a1ab4e568d9c5a6d8d8b640dac6d8369ad46e3633999b38c6b3606cda366e370c1ad356b0d6a6b35818d9b1c6b69c35b388d99cce6074b59b4cd1c1ccd70db0db16cba635b20d9b1c6ce8d98d6ce0d674cd01b2d93635b1726b435a6c6ce2d9c4d681b4da1b362da5359acd1b362359b3346b4d68735ac0d96b4a6ccdb0b6a51ae6358d4d66ccd1ad4d680d69ad1ad35a830
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrllrrrl part_llrlrrrllrrrrlrlrrlrrllrrrr

theorem part_llrlrrrllrrrrlrlrrlrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrllrrl part_llrlrrrllrrrrlrlrrlrrllrrr

theorem part_llrlrrrllrrrrlrlrrlrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrllrl part_llrlrrrllrrrrlrlrrlrrllrr

theorem part_llrlrrrllrrrrlrlrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrlll part_llrlrrrllrrrrlrlrrlrrllr

theorem part_llrlrrrllrrrrlrlrrlrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb4d8da635a9ad1b634e60ead1d0d6b4e1d3ac0d5b38e391acd8d69b1acd06db340d6a6b51b2e536686d368b5a9ab5079d0c6b5a35cc359ad1ad60ead1d6906cda34d9b0db1b61c369ce3646ccd8cda6d80d56b46b4d68732d69ad03a5ad98f21accd635a6b1ad3403659b2c6d68e6b42d369ad91687362ce9b16369ad1b4d5a85a6cb64d696b530b40db1b60
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4e36c70d69c6d9360d9b1b60d6a6b46cb94dc86b535a8d6ca6b50736c0e71ce1ce1b4cda6369c6b4da0d836367368761b59ad0f06cd36c366b635a87606cd68d9ad07386cd8b94d9c8dad1b62738395b629b2e51b3636c2da535b46d8839b5a09b62d9cb0db19b6630cda69b31ad4da36726c1b10da67386d3369c1ad4d68d6a9ad0da6c5ad4d6a06d8da66d386d3369c06b64d6c8dc9b435a6b46d93681b1b34db0dad35a1d835a9b46cd936c0d9ad1b360ec70d5ce29b2e51b362d6c539c6cd886ad94d6ca35b32738e506cd68d9ad0636c746b58db306cd87386b5368d9b626e0d6a6b46ce536c836c6cd820
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrlrll part_llrlrrrllrrrrlrlrrlrrlrlr

theorem part_llrlrrrllrrrrlrlrrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cda366cd8c39b360e636c71ad1b2d986d8d68d9b1b1b60756a3a8366da1c6d8c6b4d9b0db36074b6d3863569b31ad4d99b00ecd9b0d9c1b9c1b368db1b0e6cd839c873393d3836db071b31ad366cc36cd803726b945a6ad94d5b28b46ad4d5ab0d5b3582e4d699ab53686ccb56a6b419b21ce2b4db26d15a8d5b3586ac66c9b4cb56ca6b436996cb2339c41ce0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b53a34e9d1a3656ccc9b2b651d8e8a72d9b135ad88da6d10e5a6d1ab6535aa39c535c9b46d3620
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b336c3b360d9b1b5a0dc6b51b8db1b1a1b5b0dc6c0e99b63a1b2d4d9b2366c6b4d68736c0d6a6b46cd8d366cd80366b4e366c6d8d836b4db03761ad31d681b5a6cd9a1e1da26b36c6c36cd6c0ecd87680366c71b363875a3b360e76c06d8e8db1c369ad1b36686ccd9b01b731c6cc36ccd9b6360dad35a0d9b31b5a00d9b3586cd68731cd68d9b09b3359b435b360e70d9ad1b36186cb5365cc8d9b361acb66c60d6a6d1b3643669b0d6a6b4e1b4cd618d7361ccb646cd8d6c356c66d8d81acd6a366c6cd86ce336606d936c1ab58dc59b8b0d66b1ce2cd9d858306cd8d9b0cdb1b618dcc6d1a6cd8db0c366c6d1b361b31ccd6368c6b368d6cd86cb64369b1b35a0d9b0d9b1ab399686cd66b41b00
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrlrrrl part_llrlrrrllrrrrlrlrrlrrlrrrr

theorem part_llrlrrrllrrrrlrlrrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrlrrl part_llrlrrrllrrrrlrlrrlrrlrrr

theorem part_llrlrrrllrrrrlrlrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrlrl part_llrlrrrllrrrrlrlrrlrrlrr

theorem part_llrlrrrllrrrrlrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrll part_llrlrrrllrrrrlrlrrlrrlr

theorem part_llrlrrrllrrrrlrlrrlrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd8d69ac6b4c365b1aad6436c6d6835d331ad359ac1da0d6a6b46b4d686b69368b5a9b62d06b2d4e69a5b3226ad38d69ad1cb583596b1aad9a41ad3a3a635b169cd1cd3835a6b1ad346d362d69ad035d4c6cd3599ac036c56ca6d8b51b362e536721b34d666b0cb59acd8536c56ca356b3465b668a6cd68b940
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd39a69b30d66c6ad60e9b5a0dc56ca359b1acd366196cd359ac26b58adad143669b4738d86d36c68d6c66ce06ab5a68e56b4d681b3399b1b4359b1acd3581b362d366d16872ce68d9c6c35a6cb51b3633668370b5a69b31ad35a369b068d69b1b3368e5b065b36359a6b0a0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1acda668d6cc6b43a6b3596839ab699a1e0d96cc6b6706c9ccea70d7326b66c41ab666366d1cc6b67039ab699a0356a6cb3961ace58e7166d8b03a74366c5ca6cd5a36c46ad9a35b139b606b65366c5d28d6c6c69ab668d69ad01cd68da6b41396b368e1b272cda9686ba638d6c6b46ad96839c4e96b36668e1b3621ce1b639363718d9b1729b58d91ad6366b437039d823a6b35a1e1ce2e711732da94d6a1ae6635cc6b0e6b998366c66cd8c2da9cf06b368c7370da9846b58d6c4db60db4635a6c69ad635a6b41b535a6c36d40da6b46b4d6831ad3568d6c5c6b439969b58ad472d6c4d5a0dc71729b5366b4370cdb61c610
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cdb43c335d26c3574cc6b635a1b6ac1ad1cd5b43c35a0cd9a6c6cc6cd8b53668db1b26e06c4d69ad1ad35a1acd962d69ab41b34e69a730c8d6a6b46b4e5a1cada94d6a35a9ad06ccb94da6c9b85b63226ad63a8d69ad1cb5a0d9a5ad3472ad69ad00
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrrlrrl part_llrlrrrllrrrrlrlrrlrrrlrrr

theorem part_llrlrrrllrrrrlrlrrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrrlrl part_llrlrrrllrrrrlrlrrlrrrlrr

theorem part_llrlrrrllrrrrlrlrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrrll part_llrlrrrllrrrrlrlrrlrrrlr

theorem part_llrlrrrllrrrrlrlrrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b2d4da65b322d69acd614d5a6ad646d8a36696b4d1ad362d9b11ad9a29b359b0d66b503699b8c6b4e36c70736c16b4d36635a9ad1b2d3683272d396d22d9a6ccd6191ce38b5a6c366cda1b86736c38c33666b1cb4da39a6864d66b1acd61b358b5a6b41ab53596c8836b1b86e1b16d62db139689acd8d69a6b30ea743a6e0d68b669b33586b4d6b06db072d10
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd358d69ac6b4d0eb1d0d6b1cec0d5b3346cd8d66b06dac0d5a9ad1ad366874d2d69ad07626cd635a35c6b46ccd60eb1d06cd363998da6d346d339c0d696b4d1ab69ad0396b6386cd8d5a6b00d5a96e2cdc589cb3658b71b6859b4db22d10
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8e5366cda0d9b1b2d8d686d69ad80d96a6cd1b4da359366b635b00d9b15b629cad946d2b694d9b17286d66c3b60d6a2d5ad29ad2b6c503b31e46b663ce306e2d4e68db1b26c356ca6cb51b362e5371b20365acd589b2d6b11b361ab56a6c4d6b4d88d9b036365cc6b646b66326cd8db1ac474cce99cc35b31ad0da6ccd66c06cb66c64d66b46b58c8e71cc6b9c1b26ce635b4c6ad9c406ad4d672c35b1b2cd9607386d4adb14d9b1728d9b1729b35a36c43665b3629ad92b6c51ad94d9b16d2836b474d6826cd8e35a6b46d8396b668e0d66b46c6d8cb69b11b3638d6b1ad991ab6680d96c9b2d698336c5a9cd1b639361b4ad94db16a366c5ca6d8d906e10
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab4d6c8e5371b235b346cd68738395b368a738e51b2d8d6c36b14d6c6cd6a0366b46cd68356a6b46cb4e686d2b65395a8e5729b4b5070e66b1b46cce568dc66d8c1d3686b34d635a6b472d360c34d5acd1b35a1cd8736b0e1ccb6635b3236a535b1b362356d3346b635a1cdab406d68d69ad066cb539a3669b0e5729b62d46cd8b536720d89ad8b6936c66d8e172d988cd66b1cb4d8e69a190
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrrrrrl part_llrlrrrllrrrrlrlrrlrrrrrrr

theorem part_llrlrrrllrrrrlrlrrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrrrrl part_llrlrrrllrrrrlrlrrlrrrrrr

theorem part_llrlrrrllrrrrlrlrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrrrl part_llrlrrrllrrrrlrlrrlrrrrr

theorem part_llrlrrrllrrrrlrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrrl part_llrlrrrllrrrrlrlrrlrrrr

theorem part_llrlrrrllrrrrlrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrrl part_llrlrrrllrrrrlrlrrlrrr

theorem part_llrlrrrllrrrrlrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrlrl part_llrlrrrllrrrrlrlrrlrr

theorem part_llrlrrrllrrrrlrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrll part_llrlrrrllrrrrlrlrrlr

theorem part_llrlrrrllrrrrlrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce2d3536a6d45a9b362dc43699b538b539c5ce20
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd8d69ad0d9ad35a0cd9ad35a1b366b04d9b1ad35a1b35a6c19b35a6b4366cd830d56a9aad51cb64da2d96c9ad9135a6d16cb64db221ad35a355ca9aae541b63b06ab4d568d96c9ad91726b4d68b90d69ab51ccae53995b2831ab54d5aa35b2745b2d936c89b32d96c9b64435a6b46ab95356a836c74355a6ab46cb64d6c8b4d69ad1686ad4d6a3a65729ccae5060
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb6365b23365b1ad9135b1ad19b2d8d6c88d69ad1ad35a1ad368d69ad07386acd635a6b435a6b46ad35a0c6b35a35a6b435ad1ab5a0e70d66b1ad35a1ad358d69ad0436c715d8ec29ce2bb1d146cb5a6b4365b23365ad4d6a1b2e7118d6b5a1ad19b2d6a6b4365b23039b60d66b1ba2cdd161cace5636b46b5a45a6d935b28b41365b1ab6466cb635b226b35a3365b1ad911d33a74399d30d8d66a6b4d686cd8d69ad04dc6c6c6b3663671ad3821d8e2bb1c5369c5d8e28d9731b2d919b2d69ad0d96c8c6cd63365b4e86cb64606db06b358dc59b2c3959cac6d68d6b22d3a6d45a08
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab4d68d95aa6cad50d69ad1ab5356a0e356a6ad46b4d59ab04d69ad1aad5355a86b4d68d5a9ab5071ab5356a359ab35608
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrlrl part_llrlrrrllrrrrlrlrrrrlrr

theorem part_llrlrrrllrrrrlrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrll part_llrlrrrllrrrrlrlrrrrlr

theorem part_llrlrrrllrrrrlrlrrrrrllll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ccd8e66c3a66c73360e4e5a6d91b5a9ad43b06cb5368d9b3626db01b359b0d9b3606366c6b61b366c1764ce6369d1d8c366c6cd8236c6c5adb135c86d362db46e11b35a9ad0db54365b239ab6871cd8ce6c4369b3626d59ad41acd61b35a9ad0db560d9c71b38e026ad68d6b4359ad1ab5a0d726c5b3626db0e362d9d26c40e99b1d33986cd8d9b066cb4da39b362760d69ad1b2d36b620d9b361b360e46cd8d6c2da71d8c6b4e8db2706cd8d9b068733636c6c3a66c6cd83366cd89b59ad06d96c6b643b06cb64db362366cd89d66b01b3635cc9b64366c6d3681d3a0d9b16ad686cd8b5b11b66b0e3636d871b360dad89c6c766b0e39c0c0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrlllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1acd636716d3a1b38b6710db34e66c0d9d33a63a71d30759ac0d69b2d1ad9c3589b365b1b2d906cda7474c738ba60dad36680
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrllll part_llrlrrrllrrrrlrlrrrrrlllr

theorem part_llrlrrrllrrrrlrlrrrrrllrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cda366c366c6cd8366cd86cd83a4d9b46e361b36366c1b36359ad0d9b3606ce0d6b46d986b5a36b41b66c370726b64d96a365b26cd9b10d6a6b51b4d720d9b361b366c0ec70366c6d66c1b36386cd8d9ab50d9b41ad8e86e36359ac7668c366c6d83569ab51b32d99366c6c5b363621b35a35c96b988366ce86cd81b658ecc36b47660d9b1b361cd9b039365b626d366c46b368d69366cb635a06d356c8d9b35a41ad35a36c716d8f09b38b6c7610d9b1ab5357281ad8db00
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrllrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd6936acd68366cd8db0766c0d9b591ad9b0db36035ca6b646ccd6c6b46366ce306b4da35b389b640d74c6d83596e6689b2d8d68e9ad611ce398dce0d5356cd1b38b98d681b4d696cd988d9b3636c39506ce2b536c7615a8d96cd686b45ce26cba6365cc8b9b44356a72ad46b363366c4d9726b466d4da20e9c0d6d36361ccd35a1ad69ad1b0d9b1cc6cd8d9c06b66c5b0d66c36b368d86ce398d9c73806ce1b2d8d6c8e6d1366b535cc835b31b32d35cc86dac0d9b16d35b1b09acd6366c46cd35b0d9cc4d9ccb4d73203b1c5a6cb46ad9a2e4e5c86ad3568d6c6d85b26ce337103a740
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrllrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb936cd88d9ad26d6b035a6b46cdb20d9b1ad35a1b366c0db1d8365b34e646cd8b67311acb5b348d5a6b46cd9b086b64e5b348dc6cb6c41b363996a732d90d9b1ad35a06d8db035b362c6d986ad6c8db4b06cd9b0db3606ce1b362d9a4d96c8d59ad1cd89b35b26b640e5b326cd8b646cd8b67384d9b3620d9b1ab4d686cd66b40e9c0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrllrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrllrlrl part_llrlrrrllrrrrlrlrrrrrllrlrr

theorem part_llrlrrrllrrrrlrlrrrrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrllrll part_llrlrrrllrrrrlrlrrrrrllrlr

theorem part_llrlrrrllrrrrlrlrrrrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b363670d9b382e99cc74e3986cd9b0d9b04eb1d46d8ba86cd8d9b0d9b1b3608da7474c6d3a3a61d8cda7436e61b8399b1cce9d031b398d69ad1ad3686cd8b5a6d00d71ac5ccd8e670d9b1b609b4e8dc2d9a6cd1b3636c11b38ba70d72366731b36c361399cc6cd8d9b0d6c6cd820
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrrrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrllrl part_llrlrrrllrrrrlrlrrrrrllrr

theorem part_llrlrrrllrrrrlrlrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrlrrrrrlll part_llrlrrrllrrrrlrlrrrrrllr

theorem part_llrlrrrllrrrrlrlrrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8d8b59b3469359ad1b362365b1b2d86ad9c356a26d365b1b2d903665b34d9b0c9b362da646cd8db0b59ac6c4d6b1b63620d9b1b398731b4e35a70d996b4da0e61b363366c6cd8686c74cd8e99d30db1d8335a6d1ad3b21ad35a365a6d06cd8db0635a6b45d33a63699d30ec7421b36366c3665ad3686b2d9c4369b36366c0e71cc738e60d8e99cc74ce986d8ec1ad368d69b435a6b46b4d6836c6d81b36398e99d31b4cda7076381cc0
  decide +kernel
