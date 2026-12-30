module

public import PeakReview.Proofs.MixM4.Part0040

/-! Mixed root 4, leaves 804677 through 824059 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrllll : start.l.l.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cbc70ed8d1d839738398e94e56ab2b986e4d36351e2d3b34766c6c6e03a8dd9a18db1b16c9ab66c362e711b34d4d9ac6cd82d9cd11ad35a369a5b21c8e5cd87538ed34d87072e63ac6e073693a6a21db361b0db360f295b2d69a4da2d9aad0d596cd81bb0cf135a65aa9aad4078f38395ad2d939c1cacd39c0f471d9b0d81ce39c1e954d65e4d8d8d2375908
  decide +kernel

theorem part_llrlrrrlrlllr : start.l.l.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b2ea396d9b08e7ca0cb75273e43c1e391b93616e712e99d31d384df1c1d31acd65aa763a0e71a0d6aba744759b0e8eb4d68799035a9ab651b5356a8361d38b9c61ece0e363ac5355a6a8d69b43598f66b46d81b87656d8db0359aac1e71c8ed8d0ecd8d9b0ec6c1db361b601d9b383a3d9b346b60769b03ce3987b4e01cd8adb46c58d69a966b4d6a35a6cc2d0d5ad1b36368b506b58db0732da4ecd16ad9b08f26e30d8c1ad2ed6473ba703d078f446d3698e6a13956d3688db4d85eccd8d83d0dc3ac71359ac6a8d6c9ad0d6969a07361d2e48
  decide +kernel

theorem part_llrlrrrlrlll : start.l.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrlrllll part_llrlrrrlrlllr

theorem part_llrlrrrlrllrlll : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d6ca3750af2b47715ca14d6a6b661ad35a15ad36366356b46ccd8339c43956d5738a375429d34d8cb5ca6b6986b4d6b630642
  decide +kernel

theorem part_llrlrrrlrllrllrl : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8
  decide +kernel

theorem part_llrlrrrlrllrllrrll : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x74ad9b2b46cd5686cd6366c0dc5c9b2b5a8d5a8366c6c6ce1cd9b0e6cd81ad8ce9b436c70d9b19b3631b59b40d9b1b361b36366c06cd8ad9b161b638d98b66c6c6cc4d9b31b31b3636616cd36366c6cc21ae71cc359b1c6c9b36366c3c6c0d65a6b358b4356cb93666cc1ad941b34e3638d9b1b36361ad35835b2d1ad35ac0d69d86cd8d8e70e1ad69ad80e96ad46b4b5a40
  decide +kernel

theorem part_llrlrrrlrllrllrrlrl : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce398e66cd8c39c73874d836b4d68d69ad0366c69b368e46ccd998d9b0da6d81d8cdac6c68d9b19b33698d9b01b8e335a6b0dc6c6cd680dad169b3636c366c6c1b5ac3c339b34d6c1c36731b3361b363666cc03b61b8763876cd86c1ce3b870e71b38d8e0e71ce1d39c0dad4d6c356cd806d9a3393a71c9b3636c39b1b00dc6da169b68d6b42d16b4d68d69ad0ae5356a6ad46ad4d5ac15ca1b68d8b35ad46ad45c8b5a6b46d85a6b535ac356b42dc4436e36d06cd31ad3a6e0d9ac61b66c3636c3669ac6cd8d9a1ad30766c3636d68d86cd343ccd87661cd9b0e70db806d68da6b508
  decide +kernel

theorem part_llrlrrrlrllrllrrlrr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x72ceb34766c6cc0e8dd9684da6c59b5a362d16b4d2d9b386d84d6c89b32d9b1368b6c696a439766c3874e8ecc76072e4ea781b4d88
  decide +kernel

theorem part_llrlrrrlrllrllrrlr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlrllrllrrlrl part_llrlrrrlrllrllrrlrr

theorem part_llrlrrrlrllrllrrl : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrllrllrrll part_llrlrrrlrllrllrrlr

theorem part_llrlrrrlrllrllrrrl : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8e36636cd86c3699cc731b3698db06cd8d6366c6cd80d5ca356cd33661cccda63669b33606b50d6c6726e34d99b61b606ab66c51adb19b30d6a83666c66cd366c366c1b5a366d06b33599b18dad06e35ad03669b31b36367305acd8d9b1ac26cd3666b0b56cd11acd3669ac2d66cd1356cd16d621b3698d99b8366c6ccd98366c6cd1ad9b03999c9b6339c371c1b336366c6cd0395ca36731b31b36366c16b36366c6b09b33636731b0b669acd841acd9a36c39c369b1b0d66c6b61ac9acd66c35b06ad98d6c369b036c0
  decide +kernel

theorem part_llrlrrrlrllrllrrrrl : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36399a35a6c6d8ce60d5b31acb643669b33586b4d99ac0d99a6ce363986b36366c6cc1b536cd035b272e46d35b1a1cd396c8e66d06cd336cc63b1ce06d8d398d99b0e5c9b6346cd8d3670365b346ccb59b01acd8cda6c36d1e0d9b19b3631cd69b40d9b1b361b35a366c0d99a6d36363c61b336366c6cc0355a9cacd5872b52e6c569ba2b40d6c6ad46d89b5a391ad366c366c36706b4dc366b18d5b1ab51b623666c6b6686b4c6b4d66c366b01cdad20
  decide +kernel

theorem part_llrlrrrlrllrllrrrrr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b34c36731b0db8db40da6d8d1b6336706cda36699ad8c1b4b66c39683b166cd8db0e706d8e336ce18d9a6b1b36366c03b1c7631d69ad1b41cce6366cd30e6731ce0db35a369ad01d8b4dc69b336c366c03659b8b16e38ad35b46d36856a1b2b9c58b69a95a7368e6b42b503731b331ad36366b11b58d8d8d66c6d61b21d9b0e36ce1b330ec71b668d8d81d35a0
  decide +kernel

theorem part_llrlrrrlrllrllrrrr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrllrllrrrrl part_llrlrrrlrllrllrrrrr

theorem part_llrlrrrlrllrllrrr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrllrllrrrl part_llrlrrrlrllrllrrrr

theorem part_llrlrrrlrllrllrr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrllrllrrl part_llrlrrrlrllrllrrr

theorem part_llrlrrrlrllrllr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrlrllrllrl part_llrlrrrlrllrllrr

theorem part_llrlrrrlrllrll : start.l.l.r.l.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrrrlrllrlll part_llrlrrrlrllrllr

theorem part_llrlrrrlrllrlr : start.l.l.r.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b56cd86c3599b0e59d63ad36071eb09b2b9c52d569b4d68ad435b165ad32c874bb18e674e0e5d89d3839c0eb6366c35b1b0766c1ab5ab1b3561ad8d9b0365a6ad68dad00e71ad55a9b0e599a1dc68ecc3b36366c36c1d9b00d8f2a6ba69b146e84
  decide +kernel

theorem part_llrlrrrlrllrl : start.l.l.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrlrllrll part_llrlrrrlrllrlr

theorem part_llrlrrrlrllrrll : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce2
  decide +kernel

theorem part_llrlrrrlrllrrlrl : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrlrrrlrllrrlrrlll : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5ce26c5b4d56a1b2cb66d03971ac6d39688db361da19b5a6b60c6acd58d95a738ad0d5a6cad1b2b4d9b15a81b2e4ec70d6c9b67035ad272d69036cd61d8e3c61d9b0e71e70e06d5ad46ad9b01b364e96c8db1b1a6cd68d9b03a6c6cda47638dac6d9b068371c66d9c31b356a35a6ad403bb1d06b356a46b996b4da26d16d4d695a86cd2d2d9a43971ac6b4d4d96a30766c6d87360ecd839c74d8766c38f3870766c39c766c381ad95b3561aad403656e29b636b42cdad1ad685a1b2adc5636b46c5a6b56a395a8b418d95b49ae34d93635a71ad387361a1b2b6535a5ae36364d41b88
  decide +kernel

theorem part_llrlrrrlrllrrlrrllr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7ce0e3b2cd86ad90ee3471d9b1b61b36360ecd80f98791f6383ce0738ee34780d5aa6cae6e161ab53656cd8b04e5b274b5b84793711a4
  decide +kernel

theorem part_llrlrrrlrllrrlrrll : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrllrrlrrlll part_llrlrrrlrllrrlrrllr

theorem part_llrlrrrlrllrrlrrlr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8cbb4786c936cd86c6b3566c366e03a5e5278e3791cc0f47a839c353cb91d721d68ec8975a3cb43ad1d6a127370e366356a5ab4d95a1acb6590e71ce0d9b1c6b4c6d9b0ed06b38d9a70db35a06ad4b6569b2b4356a5b2ce74588738e7406b4e70bce2791da4ea1d384d66ab539c1ccd1cdc38dc63659b8b1b4d68b46b358da696873839c732074d5a8e9ab507386c8
  decide +kernel

theorem part_llrlrrrlrllrrlrrl : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrllrrlrrll part_llrlrrrlrllrrlrrlr

theorem part_llrlrrrlrllrrlrrrll : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cb4d635a6c369b1b1b1b4b64e5a0d669cb4d986c3669ac6b4d8d9b06acd96a0da66c738d1cb936c68db1a6ce06ad9a3665a86cd399a6cc3669b33580dad1d866d69b431ab54d59cac355aa6ad365681b2e4f1c35b26e60da6b641b2e4d68e5a6c36b1b61b86b51b58b6939720d669b2d3661b81ad93972369b363439a6cd91cce6837199b670c6d8dad036c69cc6ce361b4b64d6c68d66d1c9b4d81ab668d996b4d80356a5cae526ad4b9c59b8b10d969ab668cba51b2d93599ad386e1a6ad668c868
  decide +kernel

theorem part_llrlrrrlrllrrlrrrlr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b56a6cd5a1ab66c0d71a6c8db3866d8c6ad4d56a8d5a9acd581cb4e8d6c9b0e9b40dad1ccd875a3ad9c41b6b46d681ad35a369b634366b91b366c683999b631cec03ab361ab646d6996d355a1acb66d035c6c7388766c6d86cd8d83b360dad1cce61d9b0e71d8c1b56b51ad680356a72b6586ab54dc56e2c1365b26b34d8d3599ad31c46ab64d65acd34d068
  decide +kernel

theorem part_llrlrrrlrllrrlrrrl : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrllrrlrrrll part_llrlrrrlrllrrlrrrlr

theorem part_llrlrrrlrllrrlrrrr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e5c8ee439c4bcb479721cf09399c6b1b4d365a26d1ad33663b1e0e5ad31b66c0d696b49ad2d6a439c6835a65e713c8e9d0c9acd5a9364db871b31ad358d69ac26cc83c7a1353a9d6878eb425b9d09cce3935ac6731b638366ad472d5a839c68d5b347332d946c1e5a3cb90eb475a12f51d68eb424d9a66d31d8f06b38d9a636cd81ad2d5a935a5ab588738d91cce39366cd19cc6db0f0356a6ad46b4b55aa0f1b2075a36b509a8
  decide +kernel

theorem part_llrlrrrlrllrrlrrr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrllrrlrrrl part_llrlrrrlrllrrlrrrr

theorem part_llrlrrrlrllrrlrr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlrllrrlrrl part_llrlrrrlrllrrlrrr

theorem part_llrlrrrlrllrrlr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlrllrrlrl part_llrlrrrlrllrrlrr

theorem part_llrlrrrlrllrrl : start.l.l.r.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrllrrll part_llrlrrrlrllrrlr

theorem part_llrlrrrlrllrrr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x764ec4d8ce70b5974e349da6c36356d68d86c1cba4e66cd81b19a8e5ce1b8738e1b272c766c38ed9b0d86b43b3391d9b0766c6d86cd8d83b5a3603c67c8e1ce3b334766c03a6ad47537244ec9cb591bc86836a5ba4ecc636363a709acd2e67a3873874e3c1cb535a26a83394
  decide +kernel

theorem part_llrlrrrlrllrr : start.l.l.r.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrllrrl part_llrlrrrlrllrrr

theorem part_llrlrrrlrllr : start.l.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrllrl part_llrlrrrlrllrr

theorem part_llrlrrrlrll : start.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrlll part_llrlrrrlrllr

theorem part_llrlrrrlrlr : start.l.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x75b866b0f23b8b87c0ea6ec0eb9c38e661f486ea0
  decide +kernel

theorem part_llrlrrrlrl : start.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrll part_llrlrrrlrlr

theorem part_llrlrrrlrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b969a6b4999cc3d459b34b52d64e43966cea3661d8dc3b13666cd878d81b2d9365366c5b3626cd8b64365a9aa6cd8b66c4d9c5b2072b71c6e2365ab49b29ab4d506bc71cc3666c9cb646cb64d96a0e9ab506cd66366c1e2cf36360d9b1b1b31d9b0e71b83c7603738cf10e59e8f336070db1b16d3626acb66b4362d6d1b11b36364b66cd86cd84d596b935a21ad35a36c6c5b348720ecd8739c1cec1db361b06d365a6b3516ce39359a88d9ad43ab516cd835cd8e3661acd356a6b435b309e5366b2d07359a9ac4e03db1c1db1b0765366cd86cd83e856ab529b6360771a3c36cd86c766c0356ac6ad46ad58d6ac0
  decide +kernel

theorem part_llrlrrrlrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3366c36ce0ead469c78e0d6b326b66c651ae9356cce4874b9d06cce4d9c3671cc6d368d68e6d03671b361ce386cd8ec1b36366c39b360da6d46b4d68738e9d00cdca5cad65b226cd8d8e70e71b1b0b66c6c6cd8d86b358d6366c6b0436cce46b9359a6b4da066d395d2d0c0db1b1a6cd8d8d9b06cd5ccb48d9b330e71b0d9cad5a2d99c9acd446cdc86cda366c0376738706b634d5b398e06b3668d99b3603995a9cd8e2b651acad3666c95ca1ad4d6a8daca0
  decide +kernel

theorem part_llrlrrrlrrllll : start.l.l.r.l.r.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlllll part_llrlrrrlrrllllr

theorem part_llrlrrrlrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cd8d3b3476c7303e28de84d9aad1ad35a1b630f471e66c3876668ecd81d98eb90f06d368e9a0
  decide +kernel

theorem part_llrlrrrlrrlll : start.l.l.r.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrllll part_llrlrrrlrrlllr

theorem part_llrlrrrlrrllrlll : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad5356a8da9ab560
  decide +kernel

theorem part_llrlrrrlrrllrllrl : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab34d5a366f21bc8f2771c0763706d3ca79439872f29f1439d6c6c1d4ee38e700ec7c8ea0d9e53a1cc0f16d3873638d69b40db370f06da6c1d3b8e0e3744d996cc9ad1ad23674da1b360ecc766cc6e073ae3581e5c8f2d07663c361ad368d9696a35a6c1b3668d9b00
  decide +kernel

theorem part_llrlrrrlrrllrllrrlll : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7b39c6366b3630d69b366c60357ad1e80db3629ad4da6d1a35cca6b4d68d435a6d3a346b4d69ad1a073a79838dd86369a5a6c6b49b5a3ac03d69cb90dd0eb1b07ac731d381b69c73870ecc791cf20ed38d9c3c87b31e40db36366c3b1d803b36366c366c1d71ac1d69ad1b35a1ce366d03b36366b4366c6cd807b3343b36366c368d9a6c35c9b1b03d661ecd9c35a00d6b61b16c9ad2d66ad0d96a2dc46cd8d8d9a2d99366ad1b3586cd8d9b05b639c21ad3556a369a5b63626ada6c40d9ac6b60
  decide +kernel

theorem part_llrlrrrlrrllrllrrllr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7ca370e70f96ce1da703a766c1d9c3b36635b00f93c87b2d980366c6e366986cd8db0756a3b19ad35a1d9cc7603ad8e359ac396ce635cc03b69c3d21e5b361d9ce1b6003cb169cf330e3c4e9e4771b0ece06d874f33479c6c0d80ea79c6c6c1cd8e63ce8d67330d9d806f661c720d9b1b361b61c9b36366c39b09ad4d5aa366ab6650d99b35a0ec70d5a9cab651b36659b286ccd9ad061cea3668d9358e66b46c939c6cd86cd8d9b06cd8e71ce06cd68d9c1ccd9a35a6cd0e6731ce360c1b8d8b6c6c4d6cd86c66b66c3630d9b1b1b361b31b36398d9b0c0d66b1ad36716873359ac0
  decide +kernel

theorem part_llrlrrrlrrllrllrrll : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrllrllrrlll part_llrlrrrlrrllrllrrllr

theorem part_llrlrrrlrrllrllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e53e5b6703d439833751366c6e19b3636c26c6ad52366c6cd61b35b03b33476731b36073acd81e53a876c6389ab66c4e8d558d646cd636c0
  decide +kernel

theorem part_llrlrrrlrrllrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrllrllrrll part_llrlrrrlrrllrllrrlr

theorem part_llrlrrrlrrllrllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd96e386b660d9b63c23c9d9c1d3b4e075a3ad0793a39e06b4da365a8d66b41b2d998d5b3074f3239c36b4730e9c73983969ad0ec7443c59d69ab39c586cd6b01d9ac6dce06d3b0386ecd0e799b1b380f0dd9870db1b1a6d3626cad3551ad361ad3a7459ce2c366b3603ad1d63c8ecd87907999a3b98d81acd6359b0e700f29f146cad4d6cc6d0d56a6d8f0c1dc6d86e0ee38e436cd8dcb91b0d96d81b66b39986ce70738036573a29b5a36d0b35a6ad46b5a85a1ad56367166b4d8b40d6cd1ad60
  decide +kernel

theorem part_llrlrrrlrrllrllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d9ba1b60db3371b0d6c0e59ab5363646ce9d0db074ecd838dc4d96a6c6c8e71b94d686ce700f6371b0f1c1f3873a3c9d41d8ee01b2cea71cb5935ad3a06ce7035b363634d9b1b1a398f276706cad4cd95a9ce0356a9b1e600f2769c1cdb1c366cd8f01e670ecd8d83b398db0766cd86cd8035b1c5b6389b2d8d68b65b1ad11b366c366c2da6cd86ce704d9b1ad35a1b39c19b3635a6b4366cd821ad355aa3665b326b6362d6c6c40e66b535a1b39c0
  decide +kernel

theorem part_llrlrrrlrrllrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrllrllrrrll part_llrlrrrlrrllrllrrrlr

theorem part_llrlrrrlrrllrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e4e8ed8e1d6e1b03ce361e786e0367c874e8372b946ce2d9c46d83673587360e976718f8a1e3b3a35c0e9d9981b93c741d3732639a1b4da0
  decide +kernel

theorem part_llrlrrrlrrllrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrllrllrrrl part_llrlrrrlrrllrllrrrr

theorem part_llrlrrrlrrllrllrr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrllrllrrl part_llrlrrrlrrllrllrrr

theorem part_llrlrrrlrrllrllr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrllrllrl part_llrlrrrlrrllrllrr

theorem part_llrlrrrlrrllrll : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrllrlll part_llrlrrrlrrllrllr

theorem part_llrlrrrlrrllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad4d5aa355b29aae71c50dad1ad4d6a0
  decide +kernel

theorem part_llrlrrrlrrllrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd395a72399a6e361a6cd8dd0d9c366b51b0e6c703a76c706d2d34d5b52d1b36380
  decide +kernel

theorem part_llrlrrrlrrllrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b54b4db18d6b2e5a4b646cf2a7a54366c0d5b363631ab66c6b185ab6699356cd34a1b59b0e2da91b3638dc3b361b39879b0ec0e74738738e86d8b66d0d96cd80d69b1b2d39686b64d8d96c9b2d903969d8ce61b8dc3713666cd86cd81b4d35a6c35c9a9cbae44d680d791b34db361b06b3663666b64d81b671a3666b4d80d9e953d286cd80
  decide +kernel

theorem part_llrlrrrlrrllrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d98ce4e71b51a36c70dd1bc86f2d06ce1d4ea356b2361b37436c0d99b6361ad39c6c6b606e66c36ccd981b366b360dacd606d4d6a369b50db1b606cd8e1db18f3638366d1b3a1cd8e706b64ce4d9b1b40d969d363987333b18d9b46cd986cd8d9b00dd1e4dc86bc8d9a6db0d80e6c71736389b3639b0b66c73611b3398b66e1cc4d9b1b3616ce6c366c306d3996e3235729b32d9b1b103674e86cd80
  decide +kernel

theorem part_llrlrrrlrrllrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrllrlrrrl part_llrlrrrlrrllrlrrrr

theorem part_llrlrrrlrrllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrllrlrrl part_llrlrrrlrrllrlrrr

theorem part_llrlrrrlrrllrlr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrllrlrl part_llrlrrrlrrllrlrr

theorem part_llrlrrrlrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_llrlrrrlrrllrll part_llrlrrrlrrllrlr

theorem part_llrlrrrlrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e8dc9b2b536c60e7661db18f9b878036c6f40db1ad5a87360e96ad4dc9c359a7381f13c8db36c3706da6c06d8f91f2073a39c0
  decide +kernel

theorem part_llrlrrrlrrllr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrllrl part_llrlrrrlrrllrr

theorem part_llrlrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlll part_llrlrrrlrrllr

theorem part_llrlrrrlrrlrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad35a356a6b50
  decide +kernel

theorem part_llrlrrrlrrlrlllrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd9b18d9b66c0d9b1b0d68b66c6cd6c61b3636c1ad1365a6ad4d9b11d356c3b41b365a35b19d341b45ad366c5a35b1a6d35a4369ad1b35b1a0d88db6867256cda3638d98a74d6c3d0b993599b17922d699b91e8c6cd698d9e050d966b45b33935689b36366d9b0366c6b0d9a2d9b1b35b186cd8db06cd11ad36da19c996cd698e366320e66c6cd86e36361b368d9b0eb46cd81acd8d36a6b4d6839ad878366b36346ccdad80da6b1b35a586d35a366b01acd62d359ac5b21b36363670cd9b1b61b36361366b473386cda366c15b358d9cc366b1b360872ceb46c7638366cd8c6d686d8e86cd8d9b0d9b1b360359b16a6b4d68b5a43959b2cc6cd8db0db1c2b66c6cd86cd8d840
  decide +kernel

theorem part_llrlrrrlrrlrlllrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce395ac5ce33935a439c6d83b368738dc0db8e3646ab3566c5b21d366ac1b5a64ecd80
  decide +kernel

theorem part_llrlrrrlrrlrlllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrlllrlll part_llrlrrrlrrlrlllrllr

theorem part_llrlrrrlrrlrlllrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4b56b0d996a2d935a5acd586b4b56a45b88b59ab1b3586ad6b05b8dc26ad3568d5a6ad0d5ac5ab35682d6c6d844d5a6b16e26b4b5a935a96cc8b9b116d68dad0b66c4da65acd5a1ab66b05ae37088
  decide +kernel

theorem part_llrlrrrlrrlrlllrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x738dc39c6e0ecd87383b2d9b0d836754b56b3511b366c721b368d9b06d99c8d569ab4d5a2d90e746cb966836ad4d6366c2766d403c59d9b0e70ec7072ccdb19b31b360dcb90e59b1c39c6d8738d9b18738dc39c6e00
  decide +kernel
