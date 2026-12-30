module

public import PeakReview.Proofs.MixM1.Part0007

/-! Mixed root 1, leaves 157188 through 176557 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllrlrllrrrllrrlll : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1e4dae439b61e1d8e70e70738e366cd8760d9b1b358d9b00f173361ae936c1b635723698db1b5a0d97334356c6ccd4d3666a87a80f89b9748736c2e6c738366ba9366ad00da9b51b63b0e6366d1b468db1d869b34d886cd68b6c4d99366a5d26b2366b46ab536699a86cd6a9ad41b3635a6a366cd81b4cd9b09b3534d9ac8d696b50e906d4da8da9d68bb136646d4ea5d26c80d666d8c6ccdc6c33d11cad1b639c6c6b46cd638369ad2d06cb354d659ca356a366c6cb3561b34d680
  decide +kernel

theorem part_llllrlrllrrrllrrllr : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d98dcb4371c6cd86e3c3b1ce1ce0ec71b3039b4786cc7368b5b139c71a1cda36c6d839b4db0366c39b46d35734c1b36b541ce398dc6e06cd68d9b1b360d9ad366c0d80ecc793a1d36a39b4786cd87a2e6e1b0d9ad19a03667968eb06b2d935a5ad21bc6366c1acec760d5ac9ab643726cd80
  decide +kernel

theorem part_llllrlrllrrrllrrll : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llllrlrllrrrllrrlll part_llllrlrllrrrllrrllr

theorem part_llllrlrllrrrllrrlr : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e3a6d42d6b1b1b636874cda0f1d361738d9b09ab6368f1b4366c6b4da1ce3580
  decide +kernel

theorem part_llllrlrllrrrllrrl : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llllrlrllrrrllrrll part_llllrlrllrrrllrrlr

theorem part_llllrlrllrrrllrrr : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1f267670e9878378e9b0ce71b36183d1e4ee3861e1ece0ece1acdb19cc0dd1b0e5d68766c6c3b3606b663b0e71b361ccd9c03d9c1b1d93b8d83cc798078f38f06e719b36303e0eec64dd321e703ce3c1b666ccc1b38f0db871cc39c786cd8ec1b339b0d9ac6b1ccd9a01cb99a35a7360e71ce1ce1b361cce6366c6b1b360f501d9c3733366c60e716e361ce5c9acd601cb66c761396cd8e88da9c738e70d9b0e71b3609b4e3669a9ce36684356b26ad91b36363662d96c9366c71b31748396cd8c9cb66c646d4d5ac8da6ad6400
  decide +kernel

theorem part_llllrlrllrrrllrr : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r (by decide +kernel) part_llllrlrllrrrllrrl part_llllrlrllrrrllrrr

theorem part_llllrlrllrrrllr : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llllrlrllrrrllrl part_llllrlrllrrrllrr

theorem part_llllrlrllrrrll : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llllrlrllrrrlll part_llllrlrllrrrllr

theorem part_llllrlrllrrrlr : start.l.l.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x76c70da9c6b35a0f275835a7ac766c0e70f5870dad26e91cc6d936b48e701ad3d9b0766c6cd81d4eb487b360f38d9b039d9b01b34d99a07969ac3ce2e713a06b4d6dac8ec367035a7b346b66c0e75a0f661c3699b1b4da3980eb4771726ad00
  decide +kernel

theorem part_llllrlrllrrrl : start.l.l.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llllrlrllrrrll part_llllrlrllrrrlr

theorem part_llllrlrllrrrr : start.l.l.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x759e2d9b646e1b381c7a383e47c4e5b381766c4ecd8399cc66b4d6c366b0d6c6c1e8e9d0e6c363669acd469b36340d9c7386b35721cd3363a740ecd89d98794d6b00
  decide +kernel

theorem part_llllrlrllrrr : start.l.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llllrlrllrrrl part_llllrlrllrrrr

theorem part_llllrlrllrr : start.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llllrlrllrrl part_llllrlrllrrr

theorem part_llllrlrllr : start.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llllrlrllrl part_llllrlrllrr

theorem part_llllrlrll : start.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llllrlrlll part_llllrlrllr

theorem part_llllrlrlr : start.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x73a5a4e3a9359b361b398d689b1b3668e5a6ce61360
  decide +kernel

theorem part_llllrlrl : start.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l (by decide +kernel) part_llllrlrll part_llllrlrlr

theorem part_llllrlrrllll : start.l.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b35763236738ad9b190d9b1b0b6a6b638b66c46cd9b1a5b3486cda8d84e56d63b09aec7446ce366c39b0b66c6cd1b363684d9cc6b616cd366886b94d732395acc9b638b669cc416cd4d68b66c535a6d168d5a9ac5a6cd8b43996a9b4e8b946ccb4d66c5a08d5b6651b51b3616cd665aa3558d9a26cd8e8d9c2d9a6cd1b313669b3616b4d688d696ccd89b52d6c4355aa6ccd2d6691b3596ca0b5a6c5a6cd8a6cd2b46acd9a535a10
  decide +kernel

theorem part_llllrlrrlllrl : start.l.l.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7638e70b66ad691b3686cd84e66c6ce3985cb5a4d8e6356b49cb46d308d696d33989ab52d66cd10d5b38a7363a3670b66b46cd86cd846d4d696d339882d6c6ad586d8d686b63685ad35366a35a26ad94d8d6635a6b1ad360b5a6b446cd8d8d98b666c4d99b3345acd886cd8ad9a4d69ac6cd61b3616b4d88d956ca6ccd8d98b66c41359b345b34e6689cb5a91ae9361ccd3671b0b5a66c6b4d3661356b16b35a235a96ad989ae905ab4d5a2d35b14d69668d5a6b45a6cd8a6b358ad08
  decide +kernel

theorem part_llllrlrrlllrrl : start.l.l.l.l.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d8ec2d66cd86cd9b04e9d16cd8d6c23666c6ce3985b6936366396ce26c72d3826b3668b669b3443a745ad9b0d6cd09cadb1b611b363670d9b1b360b5ce26c6ad8b4d86d363569a1399b1b3985b34d9a20b666c9b33645ad8a6b35a2d1ab5356a2d366c5a1b3364d66a2d9b14d69ad168d5a9ab5169b362d04
  decide +kernel

theorem part_llllrlrrlllrrrl : start.l.l.l.l.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cdca369d8cb9c694369b46d3682d69b32b546cd56a31b4d68da44dd389b46d98ed0b5a6b45365686d4da3996aa6cad05b2d4d96a236c6cce62d9961ad8d55b2b506d368da6cd816cd535a3669a8d9a6b426d8d8b5a6c5358d66c56b34a6b0d99b16a9ac6ab4d60b56a6ad44369b46d85acd4d989b4d8da6b43669b4d682d96a6cb511b4d8e4b59b13569ac6b4d61b358d9ac16ad35882
  decide +kernel

theorem part_llllrlrrlllrrrr : start.l.l.l.l.r.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6bb3879c0f99ce02ec71acd874e39c1da336a1aba6738366c1376387b87816e70d8dca6d0dc9a6cd8239c7387385ce373632367332d9b10e9b1b09b36366c39b1b360b9c5ce3663b1b3609b2d9a733611b34e98b66c4e9686adb193996cd98db308d996cd89ace62d410f465b4d8c9f4c63c2d66cd86cd9b04738ad9b1939b1cd86cd85b35cc8d9b32d0db1b082
  decide +kernel

theorem part_llllrlrrlllrrr : start.l.l.l.l.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llllrlrrlllrrrl part_llllrlrrlllrrrr

theorem part_llllrlrrlllrr : start.l.l.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llllrlrrlllrrl part_llllrlrrlllrrr

theorem part_llllrlrrlllr : start.l.l.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llllrlrrlllrl part_llllrlrrlllrr

theorem part_llllrlrrlll : start.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llllrlrrllll part_llllrlrrlllr

theorem part_llllrlrrllrl : start.l.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6f388bc9cb663669c6b4da075a0ee731d99b361b06ceac0d9b1e9cd1b686cd80e9e81eccd9aa6cd872e681d68d6d363635a981cb666cd58d9ab0e69b40eb46b4d9b1b1ab520764ea3b2700
  decide +kernel

theorem part_llllrlrrllrrllllll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1cb6b51cb4e51b5355aa1b36366c0d69ab4d568d9b0d66b1ad039d31e71e13b8dc39c1db1d80758e5b336c7878e03b3369b07666d3601ce9d0f64793c81ae71b1374ce9c235a6b16b3626ab568b5a436b349e91b362d693436a6ad9b11b2b5359b16ca1b536cd2355a9ad2d01ec761b0db5ad20d96ccf1c7381e8d69d6a603a71d9383ab66c74476a1e94d5b35a35a23ca6ad6941e4cea703665a69acac6cd3586aab554d56a80
  decide +kernel

theorem part_llllrlrrllrrlllllr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7a9d346ecc359c730735a8eb3187394d9b035cd3568d9b0d9ab1ad80f27e18ece74c3819ab9c6c4d996cd8d9b08e659cca355b363626b62e9d1ce846cd8ec2d6c744d99a9acd985ce20d9b6646cd1b5356cd88d9d8cb501e71c3ae43c9d9b0766b470f303c63665a6cd8a6ccb4d9b146cd95366ca86ab3554d5a80
  decide +kernel

theorem part_llllrlrrllrrlllll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.l (by decide +kernel) part_llllrlrrllrrllllll part_llllrlrrllrrlllllr

theorem part_llllrlrrllrrllllrllll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad4b4cd3666cd169d29d2b0d569ab568aad50
  decide +kernel

theorem part_llllrlrrllrrllllrlllrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce70f30da6c6cad51ad35a1cd39a399ad04dce1d86b4d568d58e69b46cd6823674c7538ee27906ce71d4e074ad334d95aa6a6ac26cd8e66c36738e70356aad10e71b4da1ce3616b4d4d4d69ad1b309ccd9a399b0b5ab246ce3668d9a6b439c6ce1b3635a0b5a93669aa7336366a143ccd8ec2766c7446e70ec35a6ad1ad31b35a359ad04f38761aad5356a21ab5a6cd86cd84d5acd4d688ec761cd8da1ce39c16acd3599a89d8e366c366c2d5ab440
  decide +kernel

theorem part_llllrlrrllrrllllrlllrrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1dc6e1cd836ccd9ac740e74f21ce7581b1ada9d690dd30db1b67406cda3c3d1c6e361e60d9b1ad35356366a6b00f16d8e70e706d66cd3581b39b0d9b60db1e0ec71e63c0da6c7386d8db0d9ad0e71b074d5acd00
  decide +kernel

theorem part_llllrlrrllrrllllrlllrrr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x764dd0ec6c39c35d46bad21b8f06e35d4371b80dc6c6738e70c6ccd9b0d9a74b91ad351ccd68d69ad00dd1bb398e701b64e66b51b363669b3601b36b5839cb4b671b1ad4073790da766c396d8d80e6ec1cd9c6ccd96807d263a36d6c4c7981b63572369d0dcd1b36836cd99ac1b66b41acd3a6ad5a0d969753a074e398eb19b621da36b359b03ad1b56a0d9b1d3b0d80d6c6acce5a66a80dce1cd86cd87334d9c73073398d9b1b1ccd83a6ad6606b636d90dc760e6c736a1b8db03974e0d973346b4d4d5366c6cd1ad35060
  decide +kernel

theorem part_llllrlrrllrrllllrlllrr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llllrlrrllrrllllrlllrrl part_llllrlrrllrrllllrlllrrr

theorem part_llllrlrrllrrllllrlllr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.r (by decide +kernel) part_llllrlrrllrrllllrlllrl part_llllrlrrllrrllllrlllrr

theorem part_llllrlrrllrrllllrlll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l (by decide +kernel) part_llllrlrrllrrllllrllll part_llllrlrrllrrllllrlllr

theorem part_llllrlrrllrrllllrllr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x72e71ce1d8e704f1b61f06d8d9764369bc8371ab86d8dc079b361b6c03ce1dc1b34e66c26e8e9b0db1b780f1b61b63c6e80f1c731bb238e7035b33598d9b1ad300eb46e39b0d9b0dc787386e370e701cce63a39b1cdc1b8db073639bb0371b6074e3b1d01e3365a72d0e672cd60ec761ab4d96a1ce355ab00f38f09dc6e1cd83d8c1e2e71cc738e61371b61f06e3743c70dc6e1b8f01d6c6b4d1b366b401d8f16cdc39c3670366ad61cce6e8371b60de0f31d1b670ec03b361d9b073365b272e4399cb4d68036b589c6ad58ba4c73346d9a733613ad88d5a9ccb516acd5a89d28eb499b4b4c0
  decide +kernel

theorem part_llllrlrrllrrllllrll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l (by decide +kernel) part_llllrlrrllrrllllrlll part_llllrlrrllrrllllrllr

theorem part_llllrlrrllrrllllrlr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e666b939839adc6d878f0720e7c4c763c5b3c398d83cc740f271f2360d96e38e709ad2f1c731b8e39c11b4d8b5a6c4d96a72d916ad4d96a21b96936b36688d9b16cd89ad8ba41b5ac365ce362359ac6d362d69b10da9b99a6c46cad94d9b16cd203cdc36c361b7338e71b31d8078b9c673360ece1b59b3364074e3c9c1d69cc9b30eb4d93660ea73359b1b34475399ab520f2791ce06ce39c2e99b1399b1b38e61756ad08e5a5ad26b52d0d66ca738d8ba46ad64d9a6c5d20d9b1b315ab4a6b36668ad6a51b2b53546b4d99b15aa35a6ab500
  decide +kernel

theorem part_llllrlrrllrrllllrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_llllrlrrllrrllllrll part_llllrlrrllrrllllrlr

theorem part_llllrlrrllrrllllrrlll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce398e71cc2d366c53669b36169ad8a399cc733985a6cd8a6cd8d9b0b4d9b1435572a6ad5455ab55a2a9b53a8ab56a6ad4550
  decide +kernel

theorem part_llllrlrrllrrllllrrllrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7998ecbb10ecd8e6793a360d9b606b66c6c359d4780ec9e71b078b99b1ce0db61c7663ac39d01d9ccd870ecd9a383d3a16e6368d5b1ca8e59ca6cd8b66c473360e66c6acd81e98b59a6b351b33500
  decide +kernel

theorem part_llllrlrrllrrllllrrllrrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae747387383666b8db2b66435c756cc8366d86e3b00e9d9c399d981bb3436cd8f01b8de074cd8ea67306dca3b8d872f1c7381dc6c3974ea36039b664799b0f3360d9b1d38e706cd8e9c738039d9c3b3073b361d9c03b362d9b131d6b498756a63aad4c03ce174e8ecd1d0d99786cd8f0d6b0c396b472d9b06cd8b66c474cd8373a1ba9872d4e5ace839c079c2ec99b1b363a2cda5472d68e5359b16cd88d9b06d8da396a66c06bc639d4764f363708379c3b380d673459b38e6366cc2c74ad5ad146cdc2e67384e9748d986ccb39c716356c59b34da28d9b16cd89ad8b5b11b3603c6731e53a8ecd4dac2767106ed387981b335366b0acd359ac566a395669b362b3500
  decide +kernel

theorem part_llllrlrrllrrllllrrllrrr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7cc7c87a378e06cdb323b387667075c6c3b3a3601d3c8d9e70f300e5b368d9b4366c3c99b1d68e3967286b980f26ef207c1b9933ae26366730d7386733c3cc718d974e886cf386b61aba501cd8e9c72cdd90366e0d9b1b360dec70ece0f261d31caad9c558d5ab00
  decide +kernel

theorem part_llllrlrrllrrllllrrllrr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_llllrlrrllrrllllrrllrrl part_llllrlrrllrrllllrrllrrr

theorem part_llllrlrrllrrllllrrllr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llllrlrrllrrllllrrllrl part_llllrlrrllrrllllrrllrr

theorem part_llllrlrrllrrllllrrll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llllrlrrllrrllllrrlll part_llllrlrrllrrllllrrllr

theorem part_llllrlrrllrrllllrrlr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ed1d673a06f03738ee383a6771c03e3c783e701e2e6e874ddc06d3b323cc798770f01cce6ec0da75b0eb60079c738738e6c0e78f07c1d6938e636c9d1d383666cda1e638e66c00df0cde1e07e18f339d3a0e0f8f1c39e381f0b676473a1b3b06d6c39c6c37663a800d6b174e3a6369c74e09cb669b3611e63cc2e9d61365874b99b1ce36136b988d99a6ccd985ad366689d286cd362d9c6d38738e704d6c5b36366c23cc7685d4ea273a28d5b16e38e63671ce09cba674e846cd8da6366c6d360b666cc6cd35984d66ad16d880
  decide +kernel

theorem part_llllrlrrllrrllllrrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llllrlrrllrrllllrrll part_llllrlrrllrrllllrrlr

theorem part_llllrlrrllrrllllrrr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d3e2799cd870339b866cd399a361ce370f8399b1b3398351ce398e70b6e1b86b635d906e370dc6b81ab5a0ec71763886cadc6e1ce1ab6683669cc5ae8f64371c371b686e3c0c399ad4733a1cdb0ec2db1d841e66c68f3398d86b383656e370e70d69ad0732e50e7669b06ccb6c786c6b60766c3ac399c73203e331e7179c21e713b6c360f38e9d13879c732701c6e370e70d69ad0db1b61b135c7656ca1ae3ab6641b8ec371d816cd8d66a6b346b3582371b87361ad8763b0d89ae8f4371c371d86e3c0b66c6acd5359a843ac9a9d3a362ec91d93653a71b1748357319b361d8c9cab66ac3b360ba9d446b4d93663359a9ac4d5a6ac6cc9ad35a366916ab535688798ce958d66a6b35358b9900
  decide +kernel

theorem part_llllrlrrllrrllllrr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llllrlrrllrrllllrrl part_llllrlrrllrrllllrrr

theorem part_llllrlrrllrrllllr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_llllrlrrllrrllllrl part_llllrlrrllrrllllrr

theorem part_llllrlrrllrrllll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llllrlrrllrrlllll part_llllrlrrllrrllllr

theorem part_llllrlrrllrrlllr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e9d682fc4f89d4e5e3b839e0e40ee078b99f1e18de3c2e71ce10ee3b0f1c1b671ce39c366c738738d803c74e0f1789cbb15ce3b1d836738235d8ae71d8e1b39c107b1d800fa0
  decide +kernel

theorem part_llllrlrrllrrlll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llllrlrrllrrllll part_llllrlrrllrrlllr

theorem part_llllrlrrllrrllr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x77ce1d99ccc1ce786d07a3b19cc6374a1e63ccce60ec6b59b303ad1cb1b540770f835bc4d8dacd989b0e738c6c6d99ccc4db006cd8e7b366c07d07366c636acd688db3626d9b10eb1b2c6d66c61b658db3620399cc7ce0fcc7603d9b07b3580e7e3c07b360f66c0369b46d31b694e5a35a6d006f387999b3607666cd86ad9b1074f23b2d40f1c6f1cb1b46d4db07638da3c69b600d99ea6cb61b65a1ce360738e63e47b38d9b01f641b65365a8da9b439b1b546d356800
  decide +kernel

theorem part_llllrlrrllrrll : start.l.l.l.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_llllrlrrllrrlll part_llllrlrrllrrllr

theorem part_llllrlrrllrrlr : start.l.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f4f333667303ccd8e719ad35a03791d6cc06bd68e5b335b036cb583a7586e018f9c7319e71cc4edc36c36706ce360e5ccd2799b1cc3ad340e74d1d4e9d00ecc7b4e8d86b666cd81d99b4d83ca1e669b0d96cb66c0d6cd8d66c1ad5074ce98e99d300f173398cda9d58e1b359874e98e6c07663666b58d96a365ace86cb50d5ac9b333643674c6cd803e27661e713b300
  decide +kernel

theorem part_llllrlrrllrrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_llllrlrrllrrll part_llllrlrrllrrlr

theorem part_llllrlrrllrrrll : start.l.l.l.l.r.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7c9e4370d9e9d1b0f261ae5b386c0f4e1d86cd9a35cd03f845ec760d6b3583d3874b9c0f1738c6d4d6c366b60d66b1d3a0798ec399b5c8dae606e6c0dce20e66e3874c7671b1ab435e31b9c40e5b31b9c47638d9b1b0b946cb71c3369ae46da1d8ec39c13b15a9d4e2c1da8f2539b3366c26cd01cb76383c5db0f41dcc73d0dc1ce703c5ce39c36cd8766803f13b631e761b8036c9b1d3a366b1b360ce713b3614734e5b3636c16a766c286ce359b0b5366c6cd85a399b385a9b36366c2d0f53a2b1d540375a8c72db347606b99ce0eccc772837583ac71d672a1ae0ecd8da99a3726c72d07a790cd69b351acd9a00
  decide +kernel

theorem part_llllrlrrllrrrlr : start.l.l.l.l.r.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d6e71ce0eb47666cc0dce3478db03a738f38781d3b1da00dbb46f0763873636c03b6cb987a076d8db0ed876c00
  decide +kernel

theorem part_llllrlrrllrrrl : start.l.l.l.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llllrlrrllrrrll part_llllrlrrllrrrlr

theorem part_llllrlrrllrrrr : start.l.l.l.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e5b98ec67718360b96e71b336703b9077471b8cdc6e0766368f4e8d87539c074f260f4ccc7673391b5a3a61d339ad0075e20
  decide +kernel

theorem part_llllrlrrllrrr : start.l.l.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llllrlrrllrrrl part_llllrlrrllrrrr

theorem part_llllrlrrllrr : start.l.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llllrlrrllrrl part_llllrlrrllrrr

theorem part_llllrlrrllr : start.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llllrlrrllrl part_llllrlrrllrr

theorem part_llllrlrrll : start.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llllrlrrlll part_llllrlrrllr

theorem part_llllrlrrlr : start.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3639d1ceb621b3a39d904d9b1d38e70e9c76a4e0d8366c738e70e7473826cd8e71cc738e704366c6b3a3670ec709b363a71d993874e3a706c1b34ec71ce1366c7938e70e71ce0c0
  decide +kernel

theorem part_llllrlrrl : start.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llllrlrrll part_llllrlrrlr

theorem part_llllrlrrr : start.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b363571c5359ac6b4e398e70d9b1b1b08d5ad1abb1c73843669acd86d67146ac3e85d4e8e2b66c64eb351d61d8ecc33636c746b33666c1d63a86b4e11cce715b8d8c875363616ad4e9b1cd1b3616d35a364d988d9b636c3670b669ad1b10da9b951b08d5ab6ce28da8d9b09b2adb36326d6691ccad991b3610db3629b66c646d40
  decide +kernel

theorem part_llllrlrr : start.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r (by decide +kernel) part_llllrlrrl part_llllrlrrr

theorem part_llllrlr : start.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r (by decide +kernel) part_llllrlrl part_llllrlrr

theorem part_llllrl : start.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.r.l (by decide +kernel) part_llllrll part_llllrlr

theorem part_llllrr : start.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b371c78c3c78731d8d9ccd83a6cdc6c0ec6d9b0736c036a72cdc71b8835cb1ab746e1a1a8
  decide +kernel

theorem part_llllr : start.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.r (by decide +kernel) part_llllrl part_llllrr

theorem part_llll : start.l.l.l.l.ok :=
  Work.join start.l.l.l.l (by decide +kernel) part_lllll part_llllr

theorem part_lllrlll : start.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cce4d8d9b1b386c3a72d360da732d61ba0d9cad1b3671686b5a1ab64c736363a90d9b1a6c6cd8e5a36b941b38d98d8d9b1a6c1ab9935ca8db1d16b64da89b4e336c714395ab1cada7135aa074cdc6c726c3b8e1e61b366b439b0d6c6c3666ce1ca0d9cad1b371c5b036672b99361b2d9836b4d6ac39ad06ab56a58ea80
  decide +kernel
