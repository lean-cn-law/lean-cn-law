/* Private POSIX transport only. No source parser, build metadata, or cache.
 * The authenticated Python broker decides eligibility and invokes the pinned
 * compiler. Lake still schedules and owns actual output artifacts/traces. */
#define _POSIX_C_SOURCE 200809L
#include <arpa/inet.h>
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>
#define REQUEST_MAX (1024U * 1024U)
#define RESPONSE_MAX (16U * 1024U * 1024U)
#define FALLBACK 256U
#define FATAL 257U
static int fail(const char *message) { (void)fprintf(stderr,"resident relay: %s\n",message); return 1; }
static int write_all(int fd,const void *data,size_t size) {
    const char *p=data;
    while(size){ssize_t n=write(fd,p,size);if(n<0&&errno==EINTR)continue;if(n<=0)return -1;p+=n;size-=(size_t)n;}
    return 0;
}
static int read_all(int fd,void *data,size_t size) {
    char *p=data;
    while(size){ssize_t n=read(fd,p,size);if(n<0&&errno==EINTR)continue;if(n<=0)return -1;p+=n;size-=(size_t)n;}
    return 0;
}
static int send_u32(int fd,uint32_t value){value=htonl(value);return write_all(fd,&value,sizeof value);}
static int recv_u32(int fd,uint32_t *value){if(read_all(fd,value,sizeof *value))return -1;*value=ntohl(*value);return 0;}
static int send_string(int fd,const char *value){size_t n=strlen(value);if(n>REQUEST_MAX)return -1;return send_u32(fd,(uint32_t)n)||write_all(fd,value,n);}
static int transfer(int in,int out,uint32_t size){char buf[8192];while(size){size_t n=size<sizeof buf?size:sizeof buf;if(read_all(in,buf,n)||write_all(out,buf,n))return -1;size-=(uint32_t)n;}return 0;}
int main(int argc,char **argv){
    const char *job=getenv("STATIC_JOB"),*lean=getenv("CNLAW_RESIDENT_LEAN"),*path=getenv("LEAN_PATH");
    struct stat st;struct sockaddr_un address;size_t total=8;
    if(!job||job[0]!='/'||!lean||lean[0]!='/'||!path||argc<2||argc>4097)return fail("missing reviewed compiler transport context");
    if(lstat(job,&st)||!S_ISDIR(st.st_mode)||st.st_uid!=getuid()||(st.st_mode&077))return fail("not a private job directory");
    if(lstat(lean,&st)||!S_ISREG(st.st_mode)||access(lean,X_OK))return fail("missing pinned ordinary compiler");
    memset(&address,0,sizeof address);address.sun_family=AF_UNIX;
    if(snprintf(address.sun_path,sizeof address.sun_path,"%s/resident.sock",job)>=(int)sizeof address.sun_path)return fail("private socket path too long");
    if(lstat(address.sun_path,&st)||!S_ISSOCK(st.st_mode)||st.st_uid!=getuid()||(st.st_mode&077))return fail("unreviewed resident socket");
    for(int i=1;i<argc;i++){size_t n=strlen(argv[i]);if(n>REQUEST_MAX-4U||total>REQUEST_MAX-4U-n)return fail("request exceeds bound");total+=4U+n;}
    size_t n=strlen(path);if(n>REQUEST_MAX-4U||total>REQUEST_MAX-4U-n)return fail("search path exceeds bound");total+=4U+n;
    n=strlen(lean);if(n>REQUEST_MAX-4U||total>REQUEST_MAX-4U-n)return fail("compiler path exceeds bound");
    (void)signal(SIGPIPE,SIG_IGN);
    int fd=socket(AF_UNIX,SOCK_STREAM,0);if(fd<0)return fail("cannot create private socket");
    if(connect(fd,(struct sockaddr*)&address,sizeof address)||write_all(fd,"CRS1",4)||send_u32(fd,(uint32_t)(argc-1)))goto transport_error;
    for(int i=1;i<argc;i++)if(send_string(fd,argv[i]))goto transport_error;
    if(send_string(fd,path)||send_string(fd,lean))goto transport_error;
    uint32_t status,out_size,err_size;
    if(recv_u32(fd,&status)||recv_u32(fd,&out_size)||recv_u32(fd,&err_size)||out_size>RESPONSE_MAX||err_size>RESPONSE_MAX-out_size)goto transport_error;
    if(status==FALLBACK){if(out_size||err_size)goto transport_error;close(fd);argv[0]=(char*)lean;execv(lean,argv);return fail("ordinary compiler exec failed");}
    if(status>255U&&status!=FATAL)goto transport_error;
    if(transfer(fd,STDOUT_FILENO,out_size)||transfer(fd,STDERR_FILENO,err_size))goto transport_error;
    close(fd);return status==FATAL?1:(int)status;
transport_error:
    close(fd);return fail("invalid or interrupted resident transport");
}
