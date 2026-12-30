module

public import PeakReview.Proofs.MixM4.Part0004

/-! Mixed root 4, leaves 97798 through 117593 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d363659b0d699ad34364dacc6b5a18d9b466e23666c6b46cb93586b6636635a66c86c9ccd3671ac35a6b660e46b4da8d5a6d4342
  decide +kernel

theorem part_lllllrrrlrrlrlrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab9969b323b15b3364d9b19b303a9d68357498f19cc6b627334d6364d9a6c8753567504d5ac6b61ad89ad8d6c35b1ad81ccd3539b1ce06b4d35a6b4351b64d9a68ead1b360da6c1ad8d68da4d9c68d598e66cc6c1ad8da34d98d54d9b1c9a9ad308
  decide +kernel

theorem part_lllllrrrlrrlrlrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb66399ac34e669b38d86b38d66c1b235a73335986cd686ad98d9c6c6cd8e60da6b980e666cd8c6ce36d1c0d6666b3636686b36686b689ab3666a36667334d98366b46b35681ad8d68d366b61b6035b271acc74b51ad26b338d68d71b0d66c6ce0e5cc46ad69ac686b3359b0d66cc35ac4db1d1c8396c9b1b8db0d344d6c6c726d68e6d06cda333b1986cd8d37135a9b8d9c0d5a6b1c9b1b358db0e06cd8da4d69b1a70d66c9acd8d381ab69ad19a88
  decide +kernel

theorem part_lllllrrrlrrlrlrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b666c3cf03ac7839c6d136cd87c706d69b1ccd83d8ed01b35a399cb0d99a6d1b35a03a746b1b336635a1ad98e8da66a1ad27336399c9b0e66d8c72e61e4e1b36366c366730356a6d3366680da6c6b636c1ad35a1b39b09ccd9c39b1b61b3636c0d9cc6d35a1ce359ae00de389ab73879876a381ad366c3666cc398e9ac6399a4d9b19b8dc239c6b1b31b636c399a361b3364da69ac1b34d58d6c6b986b6358036b4ce687869ab4da36a26cd3636669cc365ad30d669cc6b34355a6b51ab4369c6ac46b336356c358dac6d611e98b99d1e1b8e1accd9c20d9ad86cd6c1b26e36c3473368e71b0d935a6b46878b5a6b468db16cd6359ac37104
  decide +kernel

theorem part_lllllrrrlrrlrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrlrlrlrlrl part_lllllrrrlrrlrlrlrlrr

theorem part_lllllrrrlrrlrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrlrlrlrll part_lllllrrrlrrlrlrlrlr

theorem part_lllllrrrlrrlrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x75a366c73361b8d6b603b51b4db0e6e03b5b21db40f169ce3639c6c365b361ae63681d93b1366c73361ad68d96cd01e5a3cd0366cd86d1b6386da363986cf1c36c1b5b0da9c6da0db51ccf01d38e6364d9d8e1b39a0d9ac69b35a36c0e5ad36346e36b46d80ea75c86ad34da8d69b475a00e6d686e1c9b636391ad4da8b69c478f134f1b8686cb66c365acd836b46b58366c6d0d6b1ab661b35ac1b8d8365b26ad19ad35a236b6361b363a1da39c1d4dc341b32e5395a8e5674e2d0e6e1a6dc361ae46b4cd69c31b36336c70d4d69a9b4da1a80
  decide +kernel

theorem part_lllllrrrlrrlrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6e66c731cc8ec9d1b3639c6c36d1b6380ec9ba74c0e9738d8e4e711ea0d9b1c9ad8cd9a1b5366c684db1d86ce1b26b631b68d6cd839b60db1c1b2d34d365b26b461b4e713b87a23a6acc768e701ab598d6b0db1399b1a35a6a68db26cd8c73606cccd94e56ccd08
  decide +kernel

theorem part_lllllrrrlrrlrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrlrlrlrrll part_lllllrrrlrrlrlrlrrlr

theorem part_lllllrrrlrrlrlrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ae4cd98db1b1a6ce30db361c6d366b0dc1cb91b638dad870d86b5b0d99ad35a0dc6b60db870dc6b366c1b741b380d69cad1ad3634d99b386b0359ce34d1e8f0e534e9ad86d8d86d6c38c736b60e506d58d5b8bc4d40
  decide +kernel

theorem part_lllllrrrlrrlrlrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4d9b0d6d0db1c366d86d86ce0dc6da3706e70365b26d35b06b66c36c39b5b01ad98db60db1c6e039a73878f0f1c1acd8d69b341b3635a72b50d9ac1acd8d9b1ce0e6c6b635a0d69acd61b5a06e366c35b1ccd986ce6d0366d1cd6c39b01b2d39c731e8ec0d69b1ce4e639721b36366686d366c366c6d35b00d99b26b639a7381b363669ad0d9b360e6d1ad8d9cc00db1b1c9b38d1b638e4da71a1b393636c6d8e1e3981b636c34d9ad86d836c66e38359ad1a6cd9a36c1b4cdb1c0da6dc1cd8cf186b937360da6d1a6cda36c00
  decide +kernel

theorem part_lllllrrrlrrlrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrlrlrlrrrll part_lllllrrrlrrlrlrlrrrlr

theorem part_lllllrrrlrrlrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3639c364d69b18d6c734e61b4d9a1b366c36c0d99b4d8d1ce36b46d80d5b26cd8d634e66c86cb64db1ce0d69acd86d86e35a6c03cc761e386cd26ccd98e66b0d46ce6370db11ab9c4d66c726cd361b26b6363640e719b26cd8ce46cd366cd8c1365ce31b27336d18c6da36c34d9366b5b06d87306cd8cd6a6b468d72359ab646b356c1b89cdc306b526b4d399a729cf0e50e66b1b4d8d9366c660da90
  decide +kernel

theorem part_lllllrrrlrrlrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrlrlrlrrrl part_lllllrrrlrrlrlrlrrrr

theorem part_lllllrrrlrrlrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrlrlrlrrl part_lllllrrrlrrlrlrlrrr

theorem part_lllllrrrlrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrlrlrlrl part_lllllrrrlrrlrlrlrr

theorem part_lllllrrrlrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrlrlrll part_lllllrrrlrrlrlrlr

theorem part_lllllrrrlrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6aea7a7419d2c6d3666c36b4d08f1e19b931dad90ed6c0dc3ccd86e9cc18d9b1b31b9c1b4e398ee0735a9b839b4dc06b64d66c66b435a6b61b66361b39c0db2d3646d96c9b39800e95d8f833a76183a5e63a199cb35ac7586a6e27334f109e543a761ad8e67079d81d359a3d06b4d369ad826b535cc369b0d99b386b983666cc6b91b34d3660d9a939c763c1d3b06d21b718d39e1ae3970766e06d3666c3ad06acd9b084
  decide +kernel

theorem part_lllllrrrlrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrlrlrl part_lllllrrrlrrlrlrr

theorem part_lllllrrrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrlrll part_lllllrrrlrrlrlr

theorem part_lllllrrrlrrlrrllll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1aadd58719ca72a365a69ab1aad66a6b0d9a6e334d60d39c63aa7c5a69ab41ba87a30e9d19a6e8cc0
  decide +kernel

theorem part_lllllrrrlrrlrrlllrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb9b1b63a1b390e7474d6b43d21b91ce8e678e0d9ac6ad359a1ccd6b1ad80e6b61b4d66b0dcc03e8b934d1cb93634ec7339c1cecd81cda6b43706e8e371c1b8c0d56acd1cce4b53a6ad46e8735b0f41b1b38e4c1d35672ccd41b6b0f40
  decide +kernel

theorem part_lllllrrrlrrlrrlllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cccce54dad8786d6c3c1b478ce4c3a9abc9721b1d359b4d0dc1b46ea38f61c386b4d99a36d8c71b926b698e3731835ac72d98359ccd1b358f1a36c6b478d81ad6356b3036674d5cb437035ac72d365c874d5ac1ad8d69b343a6b581b9c03566b3346b4d33719b89e33c474c0d6b1acdc7a26c1d36b20
  decide +kernel

theorem part_lllllrrrlrrlrrlllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e8dd0e6ad986b690dc6e8e836cd8763b06b5359a6b4d839c6b635b01e39d0d9ab51b9c03a6e61b4d6c1acd359ac36671cb1b398e371c9c0d6c746ad63681ba399d8e0d6b1ab4d99a872d6b1d01ae70d9b63c0d9b86b39b036671ac738e4f0d6706cd8db86368dd8763878367346b4c6e61b6b0da70ec06b359a399cc365a6b3346cd6c03b1b9876c3c36d876c06b34d668dc69c6cc6e3938e660d6c6b61cb34e666b0f19b63800dd19e26c69b4e66ce0e6e0e6d870e6b61b86e38398763c34ddb070e9d866ec3836635b1b3686d36b06d89cd8d6b1b366835b1b3581b368da6b50d36c6b4d5a873701d38d3d1b00
  decide +kernel

theorem part_lllllrrrlrrlrrlllrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrlrrlllrllrl part_lllllrrrlrrlrrlllrllrr

theorem part_lllllrrrlrrlrrlllrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrlrrlllrlll part_lllllrrrlrrlrrlllrllr

theorem part_lllllrrrlrrlrrlllrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d9c9c37271ce3b1ad5a86b4366e8e80eca759ac683ab1ab9725b21cea1e8e0de471ba8e30
  decide +kernel

theorem part_lllllrrrlrrlrrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrlrrlllrll part_lllllrrrlrrlrrlllrlr

theorem part_lllllrrrlrrlrrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce394da35734d1b8e5368db6878e31e3941d5355e38d358d074d9ab436d8391bb4d0f50f4710
  decide +kernel

theorem part_lllllrrrlrrlrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrlrrlllrl part_lllllrrrlrrlrrlllrr

theorem part_lllllrrrlrrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrlrrllll part_lllllrrrlrrlrrlllr

theorem part_lllllrrrlrrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2dd6871c9cb4366c5b1ac6d3365c9b0e6738cd0d3cb1e5e26c72e06f20d96cc0
  decide +kernel

theorem part_lllllrrrlrrlrrllrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb64e6b61b874d6c3741b36d0db078e3d1c39720ea72b665ca1ba87272e47568d969b8e4d68e60dd5b20f1cdab41bc0e5c873336359a36a6d86ce1ccd8e61b68e6371a0d6c7333663966b039c6d8e1b9c3b0dce1b606ad9a371b1b31ce368d9b00da6cd61acd4e719ca6ce33941b68e6b35680d5ac6d33663666c1d356b41cb98e9c6d383a6cb59b01b4d8d69acd686db003cb9393661cad39726c39acd86e1d8d9a733439d81b36d0dc1ba38dd470e5e300d5cad1cb936716cc8736b40
  decide +kernel

theorem part_lllllrrrlrrlrrllrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cad371c5ca39c65b8c9b5359a8d8ce6c6e10dac6ad690
  decide +kernel

theorem part_lllllrrrlrrlrrllrrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccdd18dc63670dc6cd9b07361b631b35b436c36703666e8e1e63b30d375a70706b64db306b4d66b343569ace5a0dc4d9ad46b3366399c9b1cce639606d8d9b40e69cd1a6ce9cc3700
  decide +kernel

theorem part_lllllrrrlrrlrrllrrllrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4e393671a371a6cc3738746e70db0359b31b366c1b3668dc1ad636d836c7075b2369d0db51b4e06d35a39b60dc6e0d669b36c1b39b00d5a6b46cd3639c726b06d8e39371c7236c71c9b4e34366d86d8e1b8e706cdb0e6d86e0e6d86e380359cad1ad33661ab4d9b86d866d8e30d9c6b58db071ada70e07635a35cad46b98e36980
  decide +kernel

theorem part_lllllrrrlrrlrrllrrllrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad98db0db1c36c6e1ce0f4726e39835b8e1b9c1adb46d836ce0365a6cd61b36399a35c1b3364db1b34d83669ae361b5b01b36366c36c6e0da6b46e39b01d2d99cc6b46d8d83b33646ccd98d9b30dad8d9a00e59cb1ab51cce4dc723671b31ce3981b370e366366c66cc35b1b3631ace70d9c7361b00e5729b638e4e587336c70d9c39731b07332d9c4d9b46b635b06cd87331b359ad0e7360d98365a9b1b36366366c1d38d1ad36359b347366836ce01b58d99c8d5b2c6cb663680
  decide +kernel

theorem part_lllllrrrlrrlrrllrrllrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrlrrllrrllrrrlll part_lllllrrrlrrlrrllrrllrrrllr

theorem part_lllllrrrlrrlrrllrrllrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6e633c936c71c9b638c39738d869cb9d1b0d1cd8da70d9c3718db1cd6c1b36d06ce03969ab51d2d9c660e72e1cd8763c67839cb81ccd99b0d9cb60e71b4db0d8e7073639b61e1cd806ce366359b1b30d99a6d1ae334e5b300e6ad371c67321b5a39c65b8c9ba36c370e4e6db06e1a06dac36b540e5732e646d98cf24d9b686f0727370dc341d6395e2b941b62e6b1b60dc72d86cd873637471b83678e3603b3361cb3a2f19b1ae472cda01b8d8d6b472e4de3866e487372d00
  decide +kernel

theorem part_lllllrrrlrrlrrllrrllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrlrrllrrllrrrll part_lllllrrrlrrlrrllrrllrrrlr

theorem part_lllllrrrlrrlrrllrrllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7635a6ad0e6d83ac6cd8e71b074d5ad0371b6b073c0dd471bb23872dd1c0d9b1b35872ce58d68da71b98da06cd6c366c6b4d6681b3635ac73343674d81b34d9b0d69ac73369c0d6c6cd366b0369b4d686db00
  decide +kernel

theorem part_lllllrrrlrrlrrllrrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrlrrllrrllrrrl part_lllllrrrlrrlrrllrrllrrrr

theorem part_lllllrrrlrrlrrllrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrlrrllrrllrrl part_lllllrrrlrrlrrllrrllrrr

theorem part_lllllrrrlrrlrrllrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrlrrllrrllrl part_lllllrrrlrrlrrllrrllrr

theorem part_lllllrrrlrrlrrllrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrlrrllrrlll part_lllllrrrlrrlrrllrrllr

theorem part_lllllrrrlrrlrrllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x795a3d8bc4d8395a7368d8cdc711d8bc4d8f2b476706ab6666ce30d6d8dc06ce9d81b8db56839c1b3a9d0ec39b878039d91d4eb3580eb1ce5c86e0dd471bb3623873743c0
  decide +kernel

theorem part_lllllrrrlrrlrrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrlrrllrrll part_lllllrrrlrrlrrllrrlr

theorem part_lllllrrrlrrlrrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8ec39c3663665b38ce586e38dd1c371c366c366cd6c1b706d8e1b370db0d9c0753665b38ce581b35ad0dc1bcb9393660f50dd1c0
  decide +kernel

theorem part_lllllrrrlrrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrlrrllrrl part_lllllrrrlrrlrrllrrr

theorem part_lllllrrrlrrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrlrrllrl part_lllllrrrlrrlrrllrr

theorem part_lllllrrrlrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrlrrlll part_lllllrrrlrrlrrllr

theorem part_lllllrrrlrrlrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b62dd9cb1d0761bcb935c8d9b038dd1c1cb9683659b2d361d36cb90e7660d3d1e9c1bb30365b26cb64e5c8d96c9cb906b63b1d866a738ce7181a6b63a34765b23eb42dc34f45eb09b03766c0e9e61bb400
  decide +kernel

theorem part_lllllrrrlrrlrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b9c38ec771c1cb6cd86e43b8e1c6d6b1cd6c0db3700f2d2e46ccb9d1b86e386dc1cb93406cdf2707b3203a79c61bb23d5a0738738f472e703670d66d8ec39c7381ace747339c03726b9c1b3686dc8d76381ba783d3c0dcc7660dcc7c706dc3b0ecd877003716dc370dc6e81b3a743363635b1b1b398d9cc1ccd986cdc6e07335b1ad0d730dce01cccecd876c1a6a6ecd9b038dc0de1bc1b86b398dc6ce0dac735a0d6939b1366c6cd8738d66c39c72d8d606b58d99b4e06f0db0035add83706e8ba761ce3c7073cc07713e70b343cb1d1cd730ecc6d8e39b1b6074f33606cdd0366ec8e37000
  decide +kernel

theorem part_lllllrrrlrrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrlrrlrll part_lllllrrrlrrlrrlrlr

theorem part_lllllrrrlrrlrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccb7726c1c6ead0e1cb90d96c9b1b362c6cb4d9b2e4366c739c60d3d1d7d0b06ecc0d69b2e4d686ce719b3069d68fb0b3c5837600
  decide +kernel

theorem part_lllllrrrlrrlrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1bc761db0f81ec9cc3cb980ec763727874e83a6cb5681cde91c1cb365b31ab670399b3366366cd807a3639b6370796e076d0ee06d5b3836ce39c0f51dad01ad393670d9c9b8e43666c6b661ad8d9b180ec72e93b879c0e9d1b743476b60eb6c03b34d9872ad724dc6c6dc361b8d8db1c00d6e4e39c71cd6306acd99cea31cd8d8e6d3878e61b801bc8cdd18d8d99b31b61b66361cd6c370dac6c0f9c1ec1a6cf87ac0ec1d98eb434dd9ac6b07078ce6364ec679e0e1accd9a703599acc69ad399c9b1b38366b003be21cbcd6c376079c0e6f2396e1ade1836753b207b11bc71c78f0c6cb63b1ce1b39878e80f4f14e9cba7003cbc4d872e4ec4d98e9d8b61d3b36076396731acd0e7606ce3751c00
  decide +kernel

theorem part_lllllrrrlrrlrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cdf0366f40ecec4ec1b93637270db361d8f93835ce1d2d6b46d9c03674ec078e37471bd23807664eb358d6c03c786ce790ec0
  decide +kernel

theorem part_lllllrrrlrrlrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrlrrlrrrll part_lllllrrrlrrlrrlrrrlr

theorem part_lllllrrrlrrlrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b8dc39c366379397b086cb9a743c6e8e1c76369c39b4e03aa6cb671a72d01e37c9c1ec80
  decide +kernel

theorem part_lllllrrrlrrlrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrlrrlrrrl part_lllllrrrlrrlrrlrrrr

theorem part_lllllrrrlrrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrlrrlrrl part_lllllrrrlrrlrrlrrr

theorem part_lllllrrrlrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrlrrlrl part_lllllrrrlrrlrrlrr

theorem part_lllllrrrlrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrlrrll part_lllllrrrlrrlrrlr

theorem part_lllllrrrlrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad3b272e466c8d5cb693342
  decide +kernel

theorem part_lllllrrrlrrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ace719ce0d738e43a4d5ad31c6b5a5386a366c6e1a9d8d9cc35cc1ccd9c366d0d9b1366c738db1e06d36366d80736368db136c6cdc1ad1b8db086b5366c69cd8cc26cb670cd6cc74358da9b46b536c1a9b38d5ac9b50d7381b370cdb870359b3435a9c6b54d86a6c9b334d719a366d0d59ab1b35a0d9c4e6d1da1a1b366835ac710
  decide +kernel

theorem part_lllllrrrlrrlrrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x738cdb30ce69cd1a6ce6cc3706b0d74e8c675369c3a723930d6a4
  decide +kernel

theorem part_lllllrrrlrrlrrrlrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cce718d7235b19b368c738c2
  decide +kernel

theorem part_lllllrrrlrrlrrrlrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd35a635a69b334364d99b31b3968e63666d1cb41ad3973036731b36706d36b06b626d35b0da71b6368359ac6b35b00da7469ab66399b4c391cda8d8d6a7333671b06cda035cc6b1cc738e9c1acd368e6cb81b35b09acd366369b1ae1cce61e370e6720d69b4d358399ce1b4e36c6d81acd9a36c6cd6806ad3599ad34359a9b2d3719a0db135a6ad61cb4cd698e6726b1b4e39c39681b36366b500d96ce31b646cd8cd670d9e186ad4e8d95a78a1cb989acd8d9c6c35a8dc6b611cb54d6a34d69d1b8cd8da1ace395a6d41ad21ad34d9a39c6b61b0eb46b4d8d835ad8a6d94369a6b44da6e61b46d8d6b08d9b8669b363346ce368d8d718d9b1ad1cc7336c36078acd958d95b8a6cada506b4d5ac20
  decide +kernel

theorem part_lllllrrrlrrlrrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrlrrrlrlrlrl part_lllllrrrlrrlrrrlrlrlrr

theorem part_lllllrrrlrrlrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrlrrrlrlrll part_lllllrrrlrrlrrrlrlrlr

theorem part_lllllrrrlrrlrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b33a719ce8e1b0d66b1ab598d6c359ace0d93a747599b0760db46e869b8dd43c039c56ba4d7234d1b2e713566b34d86e36c1d3c26d6a8dad43903a7613a9b589d3a468
  decide +kernel

theorem part_lllllrrrlrrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrlrrrlrlrl part_lllllrrrlrrlrrrlrlrr

theorem part_lllllrrrlrrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrlrrrlrll part_lllllrrrlrrlrrrlrlr

theorem part_lllllrrrlrrlrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b6636d0e4db17498e9ae61ba1aec4e8366c9b391ccd6c6c68e71cd6c381b3a718e71b36363906b65a89ab4d99a7330db0da59b8e70cd91b43946ccd9e31b4371e8c6d1cd8da6cd87360dc6da3c03672d346b3539c66e31cb3940d6ac674ad373a1c7274cc36c1d2da980
  decide +kernel

theorem part_lllllrrrlrrlrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ad95cc8d96cd8cd936e19cc0d5b331ad39d1ce1a6ce303a744d6b46b91a3a9d91ab67168d96ce9d0ec36e1c3606cea75a074e72d0dc0d99ad3631ce31b638e6cd86e0db1b06d363668d4d9b18db1b366c1cdc1b68e06b4d68d39b1ce1c8db1b61a359ce86ace706d89b34d9a341b4d366689ab5356a3656ccc391b38dd1c35a39726c366b686d86d8e1ccf1c3660d66b361b61b36399b383a6b41b8e39ad870735b0dc3b1ad86ec0d99b6381b34d9b0d69b1cce7035ad1b35a839b1ad8d6c1b360d9b361b61ad8d9cc39b3606cd9b436c03699b31b38cd986b936672369c366c69ccf186cb980d66b46e32e4db1c67321b4d5a80
  decide +kernel

theorem part_lllllrrrlrrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrlrrrlrrl part_lllllrrrlrrlrrrlrrr

theorem part_lllllrrrlrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrlrrrlrl part_lllllrrrlrrlrrrlrr

theorem part_lllllrrrlrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrlrrrll part_lllllrrrlrrlrrrlr

theorem part_lllllrrrlrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b59b0f237613a7646cf40d6c9b9b06d936cd81b2dc46ce63659acce826dc336cd86dc0dc6b61ce1ce8d9b0dc6b40d9738dc1cb34da6c761b38e06cce719c8e67361b8d8d9366e1b37000dac96e370d8d73239c7386e1b2d9b108d6b1dab0f50ceb4d8d986cd3659ad0673304
  decide +kernel

theorem part_lllllrrrlrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d3ab3561b3635b219d66366ad0c2
  decide +kernel

theorem part_lllllrrrlrrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3c784d66b1b34dc35a5b381ab58d9c6e1acda6c39738359b4e0d93ac74766b1b07601ad9369acd8d0db272d99cd4d873b41d3c20763b08dd9a3c866e64d6d38f1836c73879875a3c1b4d89b38e67383c6b474e1ec6c0d66b3661acd8da6d00d6e2cd9366738c6cd38e6cc7403c65cd99b30ed83a70d671d36847574e20e7873c19b8dc31cce6364d66b1a10
  decide +kernel
