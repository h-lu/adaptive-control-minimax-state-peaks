module

public import PeakReview.Proofs.MixM1.Part0001

/-! Mixed root 1, leaves 39439 through 59020 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrlrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b5b3371836716d8e36d1c366c6b4d680db1c6f0e3761c1acd99b86d353681b362dc6b86e39c1b38d71c371b381b36366c036b4d97486f2e4395b70e373870d9b1b3803999ccc7338e660db362d35a6b46b4da18d6c5a6b358d69ad08e7169b4ce98c6cd8b4d66b1ad35a181d9b10da66c73a4d68d9ba4366cd3874b46cd9b638075b1aad581ad8b59ae31ad3335b1d1d21875ac9ae5438f4e8c1cb6c71b6383b38d6a70366c5b3a39639ae8371d1ad31cd9835b1d035b1b934d9b4366d8c6a6cd9c81e9ad6074b66b31d2b5a6748606b36359ac1b66b6356b09b46b62d366c6b4d684d6b4d6b083d20
  decide +kernel

theorem part_llllllrlrlrlrllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llllllrlrlrlrllrrl part_llllllrlrlrlrllrrr

theorem part_llllllrlrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llllllrlrlrlrllrl part_llllllrlrlrlrllrr

theorem part_llllllrlrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llllllrlrlrlrlll part_llllllrlrlrlrllr

theorem part_llllllrlrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1af38675b0c79c3e0ece61c0d69ad35a0d9b8b1b39c586cd3c66c1ab53a836f3c0f38d875b03c9d99b3601acd9b1b3606d5b2368ec69b1d36b4360d69b346b359a0373363c71cc31d6c4756b1386b636c71cc6d8e371c1ad83b3623b34e66c275a40
  decide +kernel

theorem part_llllllrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrlrll part_llllllrlrlrlrlr

theorem part_llllllrlrlrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab5363749cae91b43359ac5b66c54dd2a36b1b5508d5a6ce3666b6073359d0d6a86cd69b348d5ac9b641b3a636b46c1acd4d59a86ce353535635a6cd26ad46d4d0d69ad09acd8b5cc6c7313a5ad88d9b16cd89d4a3a5ad899ad2e930d996cc9acda2d9b11ccb94d9b146ad9b135ad23596a74a0b59b155ad2a9aad5510e669acb4d35a19d2e99d3a11cda3364d968d6a366c5a6cb13666a6d9333645aad56a20e99b2b69b46c46cb59a3653566ac6d4d8d5aa686b4d685ab53621b593665d38d88e599b31b326cd3364d96c8b56a6c40
  decide +kernel

theorem part_llllllrlrlrlrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f16d8c3ba791d3a0c76cd1839f13c9ec4172cd99b0e3729ab5a71a86e06f91d3a0b72d61ab51b66361b6683793c8e985ad336365a9b0da80
  decide +kernel

theorem part_llllllrlrlrlrrlrrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b6638d9c6cd98da0db31c6ce35a9b40e9c73366c1ccd6c0db361c6b4d86d9b0e369b06ad4d8e717389b8da2d6d186ad4e716e20d9b1ccb99356a0d99b31b2d90d5a6c6cb3a535586cd8d969ab41acb65a81b6638d636a71b0d9b1b36366c1b366c1b346cd356a35b343603b31d98798e86d9b0e35b46c36cd871b68d836cd871b1b64e360366c6b46cd8d686b358e8d66c46cb535a5b21b34b5a4d6c5a366872d6366c6b435a6ce2356c9b50d96c9b362d691ad80
  decide +kernel

theorem part_llllllrlrlrlrrlrrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cdb0f0d6ce1b335a6c0d9c6ce366c1b4e399b36039b61e1ad9b06cd58dce2738b99b868e5738836c6af1c6728366c72d35c81b6c38d98db361c6b0db1b5366c1b36c1b361b36366c6cd8359b360d9b00eb661e63cc1cdb0f0d9b6360db61c6cc6d9b0e366036cd8d9a1ad66c6b606b2d64d696b486d9b18db362366c1ce5ac6cd8d9b0356b26ad6436c9b66c706cd80
  decide +kernel

theorem part_llllllrlrlrlrrlrrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_llllllrlrlrlrrlrrllll part_llllllrlrlrlrrlrrlllr

theorem part_llllllrlrlrlrrlrrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6f89d3a0cdad86ad46d9361b9a0de4f23a619ad8d6c356365a9b0db20
  decide +kernel

theorem part_llllllrlrlrlrrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llllllrlrlrlrrlrrlll part_llllllrlrlrlrrlrrllr

theorem part_llllllrlrlrlrrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e3e26d7482d69ad35b06adb1b078db036d871ce3c36c6d874db01b63ad0e399c6e339e035a6ce61d86cd68ec366c6cd61ad366c01ce70f0e6c73836672ce661b65b274ba41b6366b3671c06e8e36d86e80d9c6c7638ec7435cc1b36b1b0ec39c731b360d9a74e386cd3661ab599d236a1ad33598d99b38d706b41d3335b1ad1d201e718ee31d9b1836d871e39e0e706e8e39b1b8366ce535a1d86cd8d9cc366d00738cd68e673863596b48d6c738e70c6b3673183596b626cd8d9b0d66cd0e6c726cd8da1d06d5b3467521b6713b16b4c6cd8d68d6835ad89b34e358d99b36100
  decide +kernel

theorem part_llllllrlrlrlrrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llllllrlrlrlrrlrrll part_llllllrlrlrlrrlrrlr

theorem part_llllllrlrlrlrrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f1d936b5907c0f89f13d886b9d1e0e5cdc3c1d8b66b47601e1e71c371b8738766c0e7173361b63c39c3d03e4738cd99836e362762d9cc6d0e66cc6b61acd6072b99b1366c761ccd8d6c1b3635c6b0e66cc366c073c8e59ad8cda500d7c8d8dd9c1e63a0e1f2396b67074e838f38e399ce072e71cd86c35cc6c74d68dd0db1cd68074f383a76076359ad0d9c6cd8738d8d9a3666cc0e5b361ce366c1ad9c39c6b601e71c3cd8d83a7435b346ccd9c6ccd81ae66ce0d6b9801af2791b1d9c3b383a61c3c9d1ada70d6ce0e9871cb5a6cd1b0d6cc6c6ad358d6ac0e5b31b5388d9b0d9c6b361b36353668d66b306ce366c359a6d11ad8e64d83b266c6ccd9c6ce0e58ea600
  decide +kernel

theorem part_llllllrlrlrlrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llllllrlrlrlrrlrrl part_llllllrlrlrlrrlrrr

theorem part_llllllrlrlrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llllllrlrlrlrrlrl part_llllllrlrlrlrrlrr

theorem part_llllllrlrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llllllrlrlrlrrll part_llllllrlrlrlrrlr

theorem part_llllllrlrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6dd19bb366c0dd738035b31b73236366c6cd80fa27670366c6ecd86ccc3ad875983c7583699b1b4e3981ad8db3631b46d9b13a1b66c636b0dad31d06b581e719c9ad43ccd8e71cc21ad3e16d8da3660d9b1e36c3ac6d0dc6d835a6b40f2b96879c6c78e1ad00
  decide +kernel

theorem part_llllllrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlrrl part_llllllrlrlrlrrr

theorem part_llllllrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrlrl part_llllllrlrlrlrr

theorem part_llllllrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrll part_llllllrlrlrlr

theorem part_llllllrlrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b3356a6668d9a73360e674b931d35aa8cb53535752d31ea334d4d3a9d334de2673066ad593ccaa27a8a7a2b074ea1ad54ea274ea3272b41ad3a0
  decide +kernel

theorem part_llllllrlrlrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3359ad2b468
  decide +kernel

theorem part_llllllrlrlrrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ba4e65d8e345d1f29469b5a5b48eb4398dab51b5a5ad21d68e0b5a5d2ada66d248d738bd4ba91c722ea43a95c1d4759274b5e92b4628
  decide +kernel

theorem part_llllllrlrlrrlrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad74a92b3d2aa54ba5c99adc2e4e946b46b2d98e9748e716c9acdb0ba4366b4ac1d51ad56a49ab6752a629b8b3a53553395a9b8b91b3546b4ab950e3aa4f4ab251d2ad0e8
  decide +kernel

theorem part_llllllrlrlrrlrlrlrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd3372671a8
  decide +kernel

theorem part_llllllrlrlrrlrlrlrllrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b698ce935d2ec62d7624d68761ae4ba4d71d1ce3b05b38e8d99ad8274bb18ba5ad8c437a4ba4c1b1ae952d749749a6b2d99ad0b4ea946a274b5ad31d0e3a90
  decide +kernel

theorem part_llllllrlrlrrlrlrlrllrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ae2d724e5b336c26d6cc435e92356d3b09b2ec713a5b336b421ad2e936b627a40d9ad60d7a519ab98ba4d6b662e90dc1ba0dc716e3709b2d939c5cc8733c62d69371b616d637309b370b59ae1072b71e1366cb643c6d1bb05cce9c26ce2da7136c6d85b58dcc206b1d38ba71366d16cda2365a9ccb64396ce85ad927929b58dc8ba4d5a94395ca74e2e711b365a86b5b0db0b5b1b61366733a16cb9988da716d389b58dcc2e90361ae62e939c5ce26cb710d74ba4c371b85b362738b9939c5ce21ad2d366e16b35c26ba40d9a35b1749a9b8b4e51ac6cda2d9b44d6e1748e65b26e2d0f25a66ad62b0740
  decide +kernel

theorem part_llllllrlrlrrlrlrlrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llllllrlrlrrlrlrlrllrrll part_llllllrlrlrrlrlrlrllrrlr

theorem part_llllllrlrlrrlrlrlrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d33a59d693870e35cc635cc5d2738b9c4d716e21ae974986cdc2d73139c5ce2738b9c43a59b370b59ae13a5d206cd1ad2e934dc5728d4d9b45ada26b62e91ccb64dc5a1d2b35a950e86b5a63a3a59b8b7135a1d835a356ab95243a59d2eb31d0ce93a50
  decide +kernel

theorem part_llllllrlrlrrlrlrlrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrllrrl part_llllllrlrlrrlrlrlrllrrr

theorem part_llllllrlrlrrlrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llllllrlrlrrlrlrlrllrl part_llllllrlrlrrlrlrlrllrr

theorem part_llllllrlrlrrlrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llllllrlrlrrlrlrlrlll part_llllllrlrlrrlrlrlrllr

theorem part_llllllrlrlrrlrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b39c5a366ae50d9b1b658356c356cc74366b62ba519ad358e716c9ad8b435ca8751d692395a6c6cae53546cd8d95a86c6b626b8ad4d52e569b8a6cd51cab5433a435b5256a7564a8db61c6cd86ce35a1b336639c5b23666b2ce94366c6b4d65a0e56b435a66b4c741b668e34d9c4e56a6c6cb3a5355ca1b36365a6ac1b1ab5621b53363a364da5b59314d5a66c5c9ab55aa4a0d56ab94b0
  decide +kernel

theorem part_llllllrlrlrrlrlrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae335376466c8
  decide +kernel

theorem part_llllllrlrlrrlrlrlrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb63d16e31d8a356cd97321aba63696d5b106d8d5ad9c41d8e8e7606d8d5b0e572b947368dd82db1d85b63b0836c78e2e572836366c6ad4d8738b9c4e56a366e1b616cd36c26d8f0b5e106cd8e717389cae506c0e572b946b95ca39739370b9a6e106d5cae506c6b98e639b4396c395d8a6ad46b535a396ad49a86cd5a9ad046d334d731af21b0d730d7316ce70db0b69b386d846b4b71c9b39c16b8e4d69b3821b95d38d172b9c48f52d072b997323a67385b3670db60b69b361b6c10da5d8e639c2db1cc6b846b997638e45ccb6c71a205b8b62d5a4d9b31b616ad23ca5a6ab5a68a375298d996b2732d91b8d36c2d5b44da6cd1b6c16ad21b4b9365ac5a35da52820
  decide +kernel

theorem part_llllllrlrlrrlrlrlrlrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4b6e1b16dc3623a5b8d36730b59a6d398436ae64b5cc91d83572b946b62dce1b85b5c36c21ae69b1734d88dcae712d5ce240d63666d368d8751ad2d9a9b44e5c8ea5aada49353574a6ad46b62d9a9b44d69721ad5a933a42356c99b57325ab9923b0e63a96e39367382d71a6b4e7046d5cc96ae64875a3834d95d4ad56d2536a310
  decide +kernel

theorem part_llllllrlrlrrlrlrlrlrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8db0e56ad46d3c2db1d85b63c20db1cae56a0d9b0d5adc986b98e5e21d3574c1b8d8e6c1b363566ac395a9cad46cd36cc2ec784d96d45b88366c74ad4e56a08d96d70c74bd48731ab72635c5cb666d8439789b81ccec61e38b65a8d9b85ccb990d5b345cd8db0b9b1b611d2d99b3616cb6688356c78e2d5a8736370b6c7616d8ec235cc5cd8db0b9b1b610363b1e1763c26ad46d36c2d6d13996c86ad98ba939a6d85d23a56ad9286ad4d8ec785d8f09ab50d9b1b616cd36c26d8f0b5c46cb668b56c939a6d85d206c0
  decide +kernel

theorem part_llllllrlrlrrlrlrlrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrlrrrrl part_llllllrlrlrrlrlrlrlrrrrr

theorem part_llllllrlrlrrlrlrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrlrrrl part_llllllrlrlrrlrlrlrlrrrr

theorem part_llllllrlrlrrlrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrlrrl part_llllllrlrlrrlrlrlrlrrr

theorem part_llllllrlrlrrlrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrlrlrlrl part_llllllrlrlrrlrlrlrlrr

theorem part_llllllrlrlrrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrlrlrll part_llllllrlrlrrlrlrlrlr

theorem part_llllllrlrlrrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a33a97a88d63666cc6e86d66b0e61ad0d6cc36719ad698cea4dae962d0d8748
  decide +kernel

theorem part_llllllrlrlrrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrlrlrl part_llllllrlrlrrlrlrlrr

theorem part_llllllrlrlrrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrlrll part_llllllrlrlrrlrlrlr

theorem part_llllllrlrlrrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d9752b895d28
  decide +kernel

theorem part_llllllrlrlrrlrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1aba5d8c56a38d699d26d698e8d5ae2d7135a1d835a356ae54935d3146e950ea3aa4
  decide +kernel

theorem part_llllllrlrlrrlrlrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b692b3a952d6b4ad19b3365a6b4a36a1d1d49ad74a929acacd52d5a6b29b351aa8aea946a2
  decide +kernel

theorem part_llllllrlrlrrlrlrrrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4b59b18
  decide +kernel

theorem part_llllllrlrlrrlrlrrrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ccb56a369e1732e64356c973636c2e6c6d846b65b345b2d9a20db1e38b56a1b4e2db1c5d8e2356c973636c2e6c6d840d9b0d9758c74bd11b1b698d716d70c35c9c1ab99878e2cf1c58da6d85b26ba2d90d5b25ada2752d1ba48d59ab1e38b3c7161b34d8bb1c4d96c5b2356c96cdb09d4b40d83666bd138d86b46b92ec7178e235ae8b5d10f52ea470da6d85ce2e646b62f1c5e3886b65b345b2d9a23752ea40d68d6c97526e29ae51a9cd36c2d6d13996c8d5c9749b8a357529a1c0f52ea474731ad96ce616cb67223ae64ba90e9c1ad1d4b55ad5b492d246e65d38d19a0
  decide +kernel

theorem part_llllllrlrlrrlrlrrrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74bc7178e236ba2d7443d4ba91c36785ccb991ad2ec7178e21b65b345b2d9a23d4ba90366c365b4cd1d1d2dc4d4f24d4d9b617326b68b646b4b71351ba4b43835a97a5a38e636ba2d74475a1ce0d5b2356e5324399738d199ea50
  decide +kernel

theorem part_llllllrlrlrrlrlrrrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrrrlrrrl part_llllllrlrlrrlrlrrrlrrrr

theorem part_llllllrlrlrrlrlrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llllllrlrlrrlrlrrrlrrl part_llllllrlrlrrlrlrrrlrrr

theorem part_llllllrlrlrrlrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrlrlrrrlrl part_llllllrlrlrrlrlrrrlrr

theorem part_llllllrlrlrrlrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrrlrlrrrll part_llllllrlrlrrlrlrrrlr

theorem part_llllllrlrlrrlrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1acb5998e8d6b18
  decide +kernel

theorem part_llllllrlrlrrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrrrl part_llllllrlrlrrlrlrrrr

theorem part_llllllrlrlrrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrrlrlrrl part_llllllrlrlrrlrlrrr

theorem part_llllllrlrlrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrlrl part_llllllrlrlrrlrlrr

theorem part_llllllrlrlrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrll part_llllllrlrlrrlrlr

theorem part_llllllrlrlrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb668ba934d9b1b616cb6689ab64b0cd5d4b31d0e9639c5b3636c26d34dac2d5ac91ce2da716e4d36b4216cd366c2d36366c6cd85ab526ad58b0d686b2d5a5d49a2ea439c6c73d2360
  decide +kernel

theorem part_llllllrlrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llllllrlrlrrlrl part_llllllrlrlrrlrr

theorem part_llllllrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llllllrlrlrrll part_llllllrlrlrrlr

theorem part_llllllrlrlrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d2ce366c59ac3a559aa6b35a3a2d34d560
  decide +kernel

theorem part_llllllrlrlrrrllrllll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1acd3d199a8e5a66a75a2d6a533560d6a4d5d32ad1d44
  decide +kernel

theorem part_llllllrlrlrrrllrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b33699a35a69a73363560e9d435aa9d513a9d514f5158db1b4731b636c396d2741b363669a8d9b1b3636681ab668d669b33581b34d4d366c6cd1d2b0d9a69b363560eaa7541b33a66c36669b33560e9d0eaa75446ad98d59736339c4e5343d0ea7513a7514359a6cd351b6a1d274a752a6aa6cd8d9a366cd836c6d8355b3346c356cd46c68d56cd46e85a8d55ad353546b54669a8356acc750
  decide +kernel

theorem part_llllllrlrlrrrllrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cf0e9c36761d38399ce0e9c763a1e83574cc74748d9b61b3c1b36c367607a38ed1e0798ec36cc760eb607638e63749e1d38397383a674e18366c7361b66c36c1ab58d86cd8d9a35b1b360dad1b60d5b3346c1ad4da6d833669b3346e846ad68d9c6c6ce36983356b4cd1aad69863ab5a16a1cd8db0db1b60d9a6cc6c366cd86cd9b06d8db07336366c34359b346d8db06d86cd98d9b30da6d83a90d9a6cd46cd8d69c366c6b4e81d26b4d68e5a6366b474b94da0d9a6a9b3635a6a0d5ad11b5a73343356cd1ab5103599ad8b4d86acd35a99aa0
  decide +kernel

theorem part_llllllrlrlrrrllrlllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llllllrlrlrrrllrlllrl part_llllllrlrlrrrllrlllrr

theorem part_llllllrlrlrrrllrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llllllrlrlrrrllrllll part_llllllrlrlrrrllrlllr

theorem part_llllllrlrlrrrllrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6f60d3ad619a35d9b06c769b43d0e43666b714d1b8cd99cb926835a6cd1ab5a0da6d1a66b8a69ad4ea2a763b0cd6c4e9c5394d69b346b36866b529a1ab4d5d2a18
  decide +kernel

theorem part_llllllrlrlrrrllrllrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd68d69ab342d6b1d1353d158d9a6cd86ccd4d9a6b4c19ad35a366c26b4a9ad6356b42e94d4356b1569b536a2aea550
  decide +kernel

theorem part_llllllrlrlrrrllrllrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b70db0e63671cc6cd8d9c1b366c366cd80db1d86c7334d6399b1ccd0d9a9b36680db31b61cc6b4d9a35a6cd06d8db0d8d5ad1d40d9b1b4c736371b41b366c366cd81b33a66c3666a6cd36606cd354d9b1ccd4366a6cd9a0d6ab1d507334d99b0d9a9b3660e9d4356ac7510ec666cd8d9b0e6c6cd8366cd86d9b01e32d9b1ccd86cd8d9b06d9a36d01d8f0ce66c6cce61b358d9b303b1c5ad35a366c0738d9b839b360db361b68366731b38e61b363668d9b1b360366c733986cd9b06d6c36c1b34d5399a6b30d99a9b34d980d9c6cc6cd8d9c1b3668db3606b3668d66ad06cd353669b30da9b60d6b1d00f31d1d8c738b669b35139c5d239c59ca1d8ce98e5c9b36639b3426b4d6d11cb935a935a40
  decide +kernel

theorem part_llllllrlrlrrrllrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llllllrlrlrrrllrllrrll part_llllllrlrlrrrllrllrrlr

theorem part_llllllrlrlrrrllrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cb66d86b6c0e71d399b80d9b361b36c1da3c36d87681b3b0d9b60ecd80eb9c3730738d6c6da36c07370e6c36d86da1cdb0db60366d86b6c1e674c0371b1ce369b6139746cd98dcc2371d272e8e906cd8dc76389ad36c6d846cd744d69b4da20399e386731b362d1e8e36d1e838e6399cc67306cda335a9b351394e95d4a6369d1a6cd9366c8d1ce2da91ab5a2cd69acd14d40
  decide +kernel

theorem part_llllllrlrlrrrllrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llllllrlrlrrrllrllrrl part_llllllrlrlrrrllrllrrr

theorem part_llllllrlrlrrrllrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llllllrlrlrrrllrllrl part_llllllrlrlrrrllrllrr

theorem part_llllllrlrlrrrllrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llllllrlrlrrrllrlll part_llllllrlrlrrrllrllr

theorem part_llllllrlrlrrrllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d2cce66738d1ae46b931ac3a9b4d6871ad4e278a72b1b33668db31b6703a6c36669b34d61b6a1d48eda19d4a36ad99a19d4a6a0d6a7550d55d35aa2b5347aa554635a9aad54668
  decide +kernel

theorem part_llllllrlrlrrrllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x763b0f1c6cf0371b1d6c0dc69b3986b9872e98c3c71b3b4366d81b4e8ece606ce70d9b3839c7a383b1d1d8ec1d6c037986e1d38d5b13a9d91d48f19b21bb0dd0e71b4da274e8d9a6cd611ce33a746035b169b1b36334e961ce2e4cd5366b16ad689a6b4c0e66c6ce61d8ec1ad6356b341ab366a370c6ad9a3743346b5356b34334d46ce6c39ce0e70e669b3361b34d4d9b1b340d9ac6d9a1ce1ab59a356b03669b3987386b58d6a1ab68dc30d9a6cd8d86cd358da6cd07535aa1ab59a356b0c6b58d5ab0cd078cd36553ce1e1b1d3b0ba9394e541aaba751699a3aa0d99a7333961cb53666d4c1ab589aab56b1c596a8ea30
  decide +kernel

theorem part_llllllrlrlrrrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llllllrlrlrrrllrlrl part_llllllrlrlrrrllrlrr

theorem part_llllllrlrlrrrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llllllrlrlrrrllrll part_llllllrlrlrrrllrlr

theorem part_llllllrlrlrrrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d69d438eb0e5c35ac6cce6c3666cd81e9d074b5b31ae5861e9d0e3a0d99acc36b35ba26870d6b319e8c36678da1cd8db0d9cc6d81ad8d9b31ad339a6a06b62d9a6cdc1ace4d69b381d35ac074d99b4d1aad9a7283d3a0eb58f28c1b638f1c7630d9b1b36366c399ad1b3680d9b17370e6c366cd86cd68366c6b35a03699b4dc86e368d9b60e71acd1b366c074d6b1aad69a81ad8b666e3586b38d3671ad3074e80733358e666cc1ba59ab58d5ad0c6d1b362d35a6b46b4d686359ad6356b420eb48733a34e9ad97898d56d33c4c1c7a751872e835acc36b369a1c0
  decide +kernel

theorem part_llllllrlrlrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llllllrlrlrrrllrl part_llllllrlrlrrrllrr

theorem part_llllllrlrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llllllrlrlrrrlll part_llllllrlrlrrrllr

theorem part_llllllrlrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b635a6cd0cd66b46ad46366c6cd8e67306e86cd3672c359b3430eb589c731d69b344e8f49c0
  decide +kernel

theorem part_llllllrlrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrrrll part_llllllrlrlrrrlr
