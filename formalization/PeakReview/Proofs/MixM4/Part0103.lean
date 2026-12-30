module

public import PeakReview.Proofs.MixM4.Part0102

/-! Mixed root 4, leaves 2022540 through 2042508 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrlrllllrrr : start.l.r.r.r.l.l.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab5368da6c36c96b626b916ae94d5a839749b45ab5361ad8b666c4e5b48ba5b626b44366c6cd1ab536366c1b36366c356a6d1b4d80d9b1b31ad4d8d9b06cd8d9b0d69b16cc86cd366c6b0d66c6cd8d980
  decide +kernel

theorem part_lrrrllrlrllllrr : start.l.r.r.r.l.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllrlrllllrrl part_lrrrllrlrllllrrr

theorem part_lrrrllrlrllllr : start.l.r.r.r.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrllrlrllllrl part_lrrrllrlrllllrr

theorem part_lrrrllrlrllll : start.l.r.r.r.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrllrlrlllll part_lrrrllrlrllllr

theorem part_lrrrllrlrlllrll : start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd698d9b0
  decide +kernel

theorem part_lrrrllrlrlllrlrll : start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d9b0db1ad83a6d87a0d99b358c7336366c61b3636635b1b3700db46ae535a1b360e71ce0d99b3631ae6399ad81ad8d9ae0e9d81cb3a58d9b19b358c39b19b358c6cdc366c606b5a395ca6ad4366d81ce39c0d99b616d8d689b58b59b3611b662d66c4d6d21ad8d68d9ac63666cd86cd8d6833666c5acd689ad62d99b6106e61ad8b66c4d6cc6b360d3666c5b4a6d8b5b10d9ac66b35a31b3635a35b186c6b63366b18d6d86ccd60d0dcc0
  decide +kernel

theorem part_lrrrllrlrlllrlrlr : start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad8d9b0e9b60dd18d9ca6cd8d986cd8d936c6cd80db1ab4e57286cd836c66c6cd8dc61ad8db18e9ad81acd8d9b383674b1b3366c606cd69cad0d9b0374669b36399b836c6b60ec6b61ba06b8d5ca74366c1b36366c36c6b60db1ad86e83c9d2c6ce70db1b41ccd8d9b18d9ce1ccd9b00d9acd61cd80da6d61cb91b8da1ab4da5728d5a9d2b94356e2d16b4db16c88d6ac6ad586d2dac40
  decide +kernel

theorem part_lrrrllrlrlllrlrl : start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllrlrlllrlrll part_lrrrllrlrlllrlrlr

theorem part_lrrrllrlrlllrlrr : start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8dc4d9b1b37036399ce16e35a26b62e66cd84365b3626ce70dc6c1c7336366c4d9cc7336c0d839b1cd8366c6c9b635b07635b0dd073633a53666e23719b3631b398d9b806d35a6b4366c1ce370366cd85ccd6c272db11b4b5b344d686ce366c2d6c6b44d9cc5b34d9b08d99b3616cd8d626d2d6cc41ae61b36c2d9b136c5b6236cc5ad89cb90e6c5cd89b39c366c1a6ccd6c36c4dac6b60d0db035b316cd3589cb5b311d2d6cc4db41ccd8b66c64d7316cd35b08d6ce16d3589cb5b3106b986ccd62db14d6b16cd88d6c5b3626cb6c4366c66cd631b335b0db11b1b34d62d9b14d6cc5b3620d73072e94d68d69b0db316adb09ae916ba4d88da5b626b46b9361b36c2d9b13696d88db16b626b41c0
  decide +kernel

theorem part_lrrrllrlrlllrlr : start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrllrlrlllrlrl part_lrrrllrlrlllrlrr

theorem part_lrrrllrlrlllrl : start.l.r.r.r.l.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllrlrlllrll part_lrrrllrlrlllrlr

theorem part_lrrrllrlrlllrrl : start.l.r.r.r.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6acd69ad0d9b0
  decide +kernel

theorem part_lrrrllrlrlllrrrl : start.l.r.r.r.l.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4d9b0e6d8371c365b26cd8d9b06b6366c369ae60366c6e0d9b0d9b1b361ad8d9cc1b4d6c39b606ba53666d88d96c9b36366c06ce6d0db06cd836731733626b62d9cc46d8b66ce1365ad88733636c6b0d9cc73366c0cd9cc5b3626cd8b99b3841cce706ccdb0db1ad0d9b31b3366c0cd9b85b38d626b62d99b3610db16cd68c6ccdb0d9b1ad066ccd8d9ac4d9b386ce35b030d7380da5b3626cb5b11cb6c4d721ad8d36c6cd833696b626cb5b106b61b362d94d9cc5b336235b16cd89b4b5b84365b89b3636466b64d6c6cd830d6c1d2b7314d5d28d729ad0d6c5b3626d8b5ce116d2d6c4d7488d7316ccd89cb6cc472da4d6873362db14d6ce16ccd88d6c5b36274b5b310740
  decide +kernel

theorem part_lrrrllrlrlllrrrr : start.l.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4b5cc4d96d88ce56d8a72dac435b1733626d8b673119b4b66c4d96b6230d9cc5ccd89ad8b66cd846b62e66d84e96b621ccd8dc4d9cc7336c0cd9b16e3626b62e66cd841adc0da5ad626b46b4d86d8ad9cc53a56d8a3a56d8a6ba41b62b5b314da5d28e5b589ad0d9b316ccdb09b62d6ce116d8b5b6135d220e5b49ad1b4d872db135c8b96d26b41b4ad6cc5396d48d6d26d0d6c5ccd89b4b5cc45d2d6c4d7221b370d98d726d1b360d69b1b361caea535c8d69b00
  decide +kernel

theorem part_lrrrllrlrlllrrr : start.l.r.r.r.l.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrllrlrlllrrrl part_lrrrllrlrlllrrrr

theorem part_lrrrllrlrlllrr : start.l.r.r.r.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrllrlrlllrrl part_lrrrllrlrlllrrr

theorem part_lrrrllrlrlllr : start.l.r.r.r.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllrlrlllrl part_lrrrllrlrlllrr

theorem part_lrrrllrlrlll : start.l.r.r.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l (by decide +kernel) part_lrrrllrlrllll part_lrrrllrlrlllr

theorem part_lrrrllrlrllrll : start.l.r.r.r.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b9722d9b3636704d96d622da5b3589cb644d9b1b361b36366c15b36366c35b1b360a72cd998ad9c6c9b33451acd8b659ac4d96b488b66cd8d9b05b366c6cd826cd99a2d9b339116ce58b66ccc4da5b36226cd8d9b0e9d0ada6b61b14d9b1b31b363915b3636636c6a28d999b16b633626cd2d9b11135c9b45ad3a26cad6c5356ca396c9ad116cb5b135b22d96c9ae44d66c56b3629b4ad6946cb64d96c888d96c9ae45ae4d689b2d9365b22d6c9ad116b2d9b1365b22d96c9cb644d65b349b2d916cb64d5b2226d2b535a6d16b4e22d6c9ad16b4e89b2d935a2d69ad110
  decide +kernel

theorem part_lrrrllrlrllrlr : start.l.r.r.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ae4da2d69d1365b49ae45cb64d688b65b626b916cb64d7226cd8b66c4d96d88b6c5b3626cb6444d69b4ae945b4ae94d726d16b93a223a569ae4e8ba516b64d68b5a744d96b6272d9172d935c889ad62e569ad38ba510
  decide +kernel

theorem part_lrrrllrlrllrl : start.l.r.r.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrllrlrllrll part_lrrrllrlrllrlr

theorem part_lrrrllrlrllrrllll : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d8ad6c5366b16b35a2366b45acd689b3635b30d6b1ad0367315b3670a6d8cd9cc51ae62cd9ce14dcc56b9c2836c56d8a6d8adb146d8ad6c5366b45d8a1b36366c3b1b60d8da35b16cdc26d8b66c46b6603669b363661b3635a1b6635b341b6635b3360dc1ace5a2d73853669ac6b46b66356a0d6cc6ad1b39689b33669b0d99ad9806b5a2dac4d9b61b360d99b1b361d36c0d6c56cd8a74d9b0db146e62b5b14db1ab1b5880
  decide +kernel

theorem part_lrrrllrlrllrrlllr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b6c6b61ba1ba30e55a9b362b951b362b994db15ad8a1ace55a8e55a9b38ae540e719a738db1b60db1b361ce81b3563569ce2b50d99b4c0ec731b629b3635b3435b1ab506b363568d9ad13666b361b3635ac06b63367318ec6cd86b639835b1b361b39c29d366c35cc507336539a728ec56d8a6d8d5a36c436c66cd8c6d8cdb186b63366c53b19b6280
  decide +kernel

theorem part_lrrrllrlrllrrlll : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrllrlrllrrllll part_lrrrllrlrllrrlllr

theorem part_lrrrllrlrllrrllr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d936731b370367386cd86d8d6c0e56ca793946cd68b94d9b1ad86d8d680d5a9cd1b2d935b1ad81b2b6536728e56ca6e2e503a6d86c6cc73366c39c6c36c6b9835b386cd9b073a06d8db0d8e71b0d96a6ce70d9b06cd8d9b0db1b600d6c6ce7073873a31b3635a366b1366cd87335b0399b361b34d61b4db301b3634da7436c6d86c39b1729b358e46d8b6c4d6c6b601aba761b1b30d99a6d98db0d8e71b00
  decide +kernel

theorem part_lrrrllrlrllrrll : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrllrlrllrrlll part_lrrrllrlrllrrllr

theorem part_lrrrllrlrllrrlrll : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ccd9b0d9b1ad98366ce1b366c0d9cc6cd9b06d8dcc0d66b45ae629b33635a35b346ad06cd8d68d66ad0d9c6cd8d86cd8d6cd8035b1ab46cd689b38d9a6c366c6b41b38d6c359b1ad0d6ce1b3359b01ae62b673853b1b361ae628d66b45ae629b363635a366b440db1b986e1b31b38d9b1ac366c6cd8d9b0399b361b33669b0366cd86ccd99b07536cc06b670e66cd83a743a751b0d9b1ac6b46b66c35686cd8d9b1b34359b1b36366c06cd8d9b1b343666c6b66c0d6cc6b666c00
  decide +kernel

theorem part_lrrrllrlrllrrlrlr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74d8d6c5366c6b66c1b36358d5a8366c6ad1ad98d5a873359b0d9b1b36366035ce19b3670c6d8d9b0d7386cd81b6366c3673853a6ce1ae62836c66cd8a74d9c35b146d8ad6c53666c6ad1b35a21b39c3366ce18d7319b39c30d7319b3670a6e6366c3673850399acd86cd8d9b1ac1b39c366cd81b3670d9b360db1b981b36366c35a8d5a72e50d9a6c6cd8d9b06cd8d9a366c6cd80d9a6c6cd8d9b06cd8d9a35686cd8d9b1b34366c6cd8d9b006b3635b360d9a6b1ab50e66b361b38d9a6b03671b3361b3635b341ad9c366cd80d731b361b39c367074d9c3731cc1d8d9c35cc53669b1b36366c1b363668d5a00
  decide +kernel

theorem part_lrrrllrlrllrrlrl : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrllrlrllrrlrll part_lrrrllrlrllrrlrlr

theorem part_lrrrllrlrllrrlrr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4d6c39c39b18e66cd86cd8d6b06ce6366cd81b398d9b360db1b60366ce1b36706d8d6c1b636730e741ad8d5a366b44d99acd86cd8d683671ad86cd8d5a1b3670e66cd80356d36c39c39c61b8cd36731b366c1d36c1b636c360356d35b0e74371873a334d9b386ccd9b06d8d7306d8d6cc3701d3b320
  decide +kernel

theorem part_lrrrllrlrllrrlr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrllrlrllrrlrl part_lrrrllrlrllrrlrr

theorem part_lrrrllrlrllrrl : start.l.r.r.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllrlrllrrll part_lrrrllrlrllrrlr

theorem part_lrrrllrlrllrrrll : start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad8f30eb1d835b36319ab4d9b1a8c6e58b5b363186ce1cb6a635d2361b363535b1b360cd9b1b361d36c1b0d9b19b36366c19b3635366e1b360c39c738359b36367066ad366c6cd831ae58b66cd8d9c186cd80d66b63639d837461b38b4d9b16cd88d9b16a9ad8b66c435a72b51b32d36716ce20dc6c1b36375c272e9e0369ad35686cd8369b51d3681b7466366c56ce29ad8ad9b146b62b66c536c56b62872b53671728e36716ce26cd8b66c4740dd19a7634ec6b60db1ad86e81b53569ab50d9b41b4d6b0da6d600
  decide +kernel

theorem part_lrrrllrlrllrrrlr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ba6668d5a6ad471b8b94e5b23a1ad633569ccb51c0d9d35a1b35a36c1cda39d03a9b2b5395ca395ca6cb643569b2b51ce2b54db15b8a06b36c6e1b86e30d9ad86d83a6d1d3680e5b627391af136c1ad8d9b0e783636c5ad89b906b66366cc35b1ad9c607636c370d8e5b626e4369d36c1b1b6366c374360da6d86d3681b8b9b1366d86e360e71b61b8da1ae6366ce036c56d8a6cd68bb146cd68b6c5366c5b3588395ca6cb94738b9b1366c721b62db1396c8da36c56d8a74aec500
  decide +kernel

theorem part_lrrrllrlrllrrrl : start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrllrlrllrrrll part_lrrrllrlrllrrrlr

theorem part_lrrrllrlrllrrrrl : start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b35b1b361cec1cec30e56a6ce2d9471b38b664d6c5b3623a1b35a335a72b94703b1ad86e87a31e63a3b1d839a74d6c06b4e56a3665a6ce2d9c4366cd683670373b0cd1b38ad994d6c56cd8a35b15b3629d8ad6c50d56a6ce2b6546ccae54d9b856cd8a078ccd731b37074db074db0e0e55a9b38ae546ce2b9535b15b36286d63355a9b38ae54035cdb0f0d86ab54dc56cca3656ca6d8b6c50d66ab51ab5366572a073b0cd3a69b6366c1b635b0dd0369ad356a1b360da6d61b4db01d2b6c536c6b1b35a2365b3589ccdb0d9c6b035b15b398a76335cc51b62b5b14d9ac5b62835b15b3629b62b5b146d8ad6c5366b16b35a21b398b66e135b16cd88db30d9b15b398a6b62cd9cc500
  decide +kernel

theorem part_lrrrllrlrllrrrrr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72b6c5371728d9729ccd8dc436c5b36272db11b46d2b6c5395b628396d89b91b474adb14e57286cd8d9b0e9b60e3a36c5b36272db11b40d99b61b63586cd98d9b3606cd98e66d8369ad81d8adb14db1ab46cd688db16cd689ccd9b0d9b1ac06d8b94e71b1b88dc6b1b626cd9b0e66d80db15b629cd9c36c51d8adb14d9ad176280e66c6c9b398e66d81ad8d9b8366b6072b694d96cd88d973626cdc371b01cd8ba5365cd88d96cd89b370e71b036c56b629d2b6c51cadb14d9b16cd6881b4d6c39b0db18e66d86d8d61ae6366cd81ad8d9b38369b60366cd8738d86b6367381ad8d9b3839b606cd62d66b44d9b1ac6b635683671ac6cd626cd9c3671ad800
  decide +kernel

theorem part_lrrrllrlrllrrrr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllrlrllrrrrl part_lrrrllrlrllrrrrr

theorem part_lrrrllrlrllrrr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrllrlrllrrrl part_lrrrllrlrllrrrr

theorem part_lrrrllrlrllrr : start.l.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrllrlrllrrl part_lrrrllrlrllrrr

theorem part_lrrrllrlrllr : start.l.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrllrlrllrl part_lrrrllrlrllrr

theorem part_lrrrllrlrll : start.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrllrlrlll part_lrrrllrlrllr

theorem part_lrrrllrlrlrll : start.l.r.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b6365a3569b2d90d6cc6b360d6c6cd61ce83699b1ad368da616b4d36635a6b46b4d826b365b2365a6ccb641acd9b0b669b4cd84d9ac6cd580b669b33616b3635a66cc26cd635ac46b58b59b36135b1b3606b4d8d698d9b16cd88b66c5ad361ad362d9b113669b4cd85acd8d996cc23666c6b4d36616b4cd98d9b16b4c26b662d66cd104
  decide +kernel

theorem part_lrrrllrlrlrlrl : start.l.r.r.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b62d4d72396d89b435729b4b5b11ad8b535b482d5a9ad1ad35a1ae4d68b5a73113699b1ae9368d6985ad34da635a6b46b4d8235c9b1b4c74b535a35c9b05cb4d68d69b0d5a9ad1ad4d6826cb536996c8d66c6b4d36984366b1b626d635b06d635b0e706cd68b59ad136c5ad6236c5b3626b68e41b4e16cb6935b1a35b1a73836c56d8a6d8b6b11ad62d9ad139720db1b09ad8b535c8e5a6b4396d26b6345ad39b608b5a7316b36272e4d68b5a6b4446ae5365a3696a6b90d96b589ad16ae539682e5c9ad16ad4d9686d62d6b135c8b65b49ad1135a6c6d31b4b4d68d69b05ad35a35a6c356a72d1ad4d6820c
  decide +kernel

theorem part_lrrrllrlrlrlrr : start.l.r.r.r.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae4d8b664e96b626b45ae4d88e5b49ad1ae4d86b62d4e5b623a5a6b41366c6cc6d32d91acb66c35a6c5b320d9b1cc6d32d91b4cb64d726c5b4c86cd3666c3666c6cb5035b1729b4b5b11b4b5b135a1ad935b1b360b66c5a9b4b5b105b2db135b1a2d5ca74b5b10d6c5acd689cb6c45b2d6c4d6c6889ae9368da636c5ad89ae46ba4da0ba5a6b46ba4d86ae53696b6236c5a6b9046b9368da636969ae46b4d82da5a9ae46b4da1ab94da5a35a6b904d96a6b4cb646d33635a6d1b4c20c
  decide +kernel

theorem part_lrrrllrlrlrlr : start.l.r.r.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrllrlrlrlrl part_lrrrllrlrlrlrr

theorem part_lrrrllrlrlrl : start.l.r.r.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllrlrlrll part_lrrrllrlrlrlr

theorem part_lrrrllrlrlrrll : start.l.r.r.r.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4cb593a5b49ad16b936235a69b31ccd8b5a6c13669ac6cd8d9b06cd8d98d65b20d9b1b346b4cb591acb64d69a5b321b363669ac359b1ab660366c6cd873a16d8b5b135a1b36364d731b360b66c726d8db045b636c36399b0d6a6b6346b4da740c9ad34b69936c5ad89ad172e93688d69b1ad31b63362e71b111cba4da35a68d6c69ce85b62d6c4d682e5a6b46b4d86b4e9c2d69b11366c6cd86b4d2d991acb64d69b16b4c80c
  decide +kernel

theorem part_lrrrllrlrlrrlr : start.l.r.r.r.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c35729ad1ad4d835a6c6cd872e9362d5a9b03666c6cd8d9a1b34d6366c6cd80d9a6c6cd8d9b06cd8d98d69b1b3606b359b0d99b336036c5ad89ae45d2ba5356a1b36c2dc6c4d6c5b36708b5b385ccd89d2db111ad8b66c4e5d23a5b626b4366c6c9ae6366d816cd8d9b0e9b6089ab536366c3a56d629ab51ab535a0d5a9b1b4d8762db135a2d749b106ad4d8da6c3a5b626b45ae4d88d726c5b4c9ad8b66c4d748ba5b626d10d9b1b31ad36366c1b363668d5a9b1b3600c
  decide +kernel

theorem part_lrrrllrlrlrrl : start.l.r.r.r.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrllrlrlrrll part_lrrrllrlrlrrlr

theorem part_lrrrllrlrlrrrll : start.l.r.r.r.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36368
  decide +kernel

theorem part_lrrrllrlrlrrrlrl : start.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b636c39b0e6c6e0d69b36346cd8d36c6d80e6c6e0d9c35a6cd1b34e6c1ad35a35a6b41b6361b0d9b1ce1cd8c6cd8d36c6d8366c6cd86d8db01cd8dc1b61b3639c366c6c35a6d8d1b3634d9b6036c6c30db1b361cd8736c386cb64d9b1b360d9b1b361ad8d9b01b358db06cdc1b3634d9b60db1b61b835ca6b646cb64d9b1b360366c6d8386b62d9b135c8da5b626b4366e16cd89ad8b66c46ce6c2d9b1396d8838db1a7385b4b6c4d686cb64db1ad83366c69b4da1860
  decide +kernel

theorem part_lrrrllrlrlrrrlrr : start.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e2db1365b23716cd89ae4366c69b8dc19b36366c371b830db0d9a6c738c6b4d9a36c69b3606d3618e5c9ad16ad4d686d8b9b139722db16d89ad11ae4d635a6c371a7316d2db135a0c36c5b626b472e4da1b362d9b13696d88d6c5b3626b9071b4b535a39726b435a6d36c19ad8b539720c6b536366c39726d16ad4da0d69a5acd872e4d68b5a6c40
  decide +kernel

theorem part_lrrrllrlrlrrrlr : start.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllrlrlrrrlrl part_lrrrllrlrlrrrlrr

theorem part_lrrrllrlrlrrrl : start.l.r.r.r.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllrlrlrrrll part_lrrrllrlrlrrrlr

theorem part_lrrrllrlrlrrrrl : start.l.r.r.r.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8db0
  decide +kernel

theorem part_lrrrllrlrlrrrrrl : start.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c36c6cd83366c5b3626d2d9b10d9b1b26ce70d9b066cdc366c35b1b39c0c3636c6cd86cdb06d36c39b06cb94d9b1b2366c6c9b36366c07363706c36c56ce629b62b6c51b62b5b14e574a1b3670b99b135b16ce622d9cc5b36c26d8b66c446cd8b66c4db16cd88d6c5b3709cb6c4366c6cd86cd8d9b066cdb0b71b1366c5b39c20e0d6c5b3709b2d6c46cb66c4d6d21b362dc6c4d6c5b366235b1733626cb66c41c6cdc2d9b1366c5b39c236731733626d8b5b10d9b1b89b39c366c19ccd8b9c536731733620e1cadb14d7235c9b0d6c56cd98a6d2b6c51b4adb14d5ca0db15ae629cae9472ba535a1b3670b99b136c5ae622d7316cdb09ada440
  decide +kernel

theorem part_lrrrllrlrlrrrrrr : start.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b2b6c5395ca395b4a6b90db16cd89b2db116d8b66c4e5b2236c5cd89b2dc45b4b66c4d7226cd8b66c4db16cd88b66c5b3626d8b66c4435c9b1ad39872b694e5ca39729ad06ae535a35a6c36c56b629cae9474adb14d5a80e5b49ad1ad361b4adb14da5d28da5ad626b41d2b6c535c8e5b49ad0d6c5b36272db116d2d73135c8874cd8d98d69b1b360d9b1b361cb94d68d69b00
  decide +kernel

theorem part_lrrrllrlrlrrrrr : start.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllrlrlrrrrrl part_lrrrllrlrlrrrrrr

theorem part_lrrrllrlrlrrrr : start.l.r.r.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllrlrlrrrrl part_lrrrllrlrlrrrrr

theorem part_lrrrllrlrlrrr : start.l.r.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrllrlrlrrrl part_lrrrllrlrlrrrr

theorem part_lrrrllrlrlrr : start.l.r.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllrlrlrrl part_lrrrllrlrlrrr

theorem part_lrrrllrlrlr : start.l.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllrlrlrl part_lrrrllrlrlrr

theorem part_lrrrllrlrl : start.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllrlrll part_lrrrllrlrlr

theorem part_lrrrllrlrrlllll : start.l.r.r.r.l.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
